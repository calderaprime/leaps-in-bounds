"""Decide what happens to each open pull request, and do it.

Usage, from a checkout of the main branch with its full history:
    PYTHONPATH=scripts python -m pipeline.act plan --todo TODO.json
    PYTHONPATH=scripts python -m pipeline.act run --verdicts DIR [--dry-run]

`plan` lists the pull requests ready to be reviewed. `run` records the new
verdicts and then goes through every open pull request in the order they were
pushed. It keeps nothing between runs but what's on GitHub (statuses, labels,
comments and workflow artifacts), so a run that fails partway is made up for
by the next.

The AUTOMERGE environment variable, from the repository variable of the same
name, lists the kinds of change to handle, out of witness, generator, lean and
literature. A pull request with any other kind is only reported on, and with
AUTOMERGE empty, all are: that's test mode.
"""

import argparse
import datetime
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
from typing import Any

from certificates import certificate_status, evidence_hash, load_certificates, load_manifest, write_manifest
from verify_certificates import CHECKER_PATHS

from . import queue
from .check import clean_environment, structure_errors, to_verify
from .decide import Conversation, Decision, ask, decide
from .github import (
    BOT, MAINTAINER, REPO, api, api_list, conflict_message, gh, git, merge_commit, run_url, set_status, statuses,
)
from .rules import KINDS, check_rules, shorten

CHECKED = "contribution/checked"
REVIEWED = "contribution/reviewed"

HELD_LABEL = "needs maintainer"
ASKED_LABEL = "awaiting contributor"
APPROVED_LABEL = "approved"
LABELS = {
    HELD_LABEL: ("d93f0b", "The automatic review left this for the maintainer"),
    ASKED_LABEL: ("fbca04", "Something needs fixing or answering by the contributor"),
    APPROVED_LABEL: ("0e8a16", "The maintainer accepts this version: merge it if its evidence passes"),
}

# Most to start or review in one run, to spread the work out
MAX_CHECKS = 10
MAX_REVIEWS = 10
# A check that has been running longer than this must have been lost
CHECK_HOURS = 7

FOOTER = ("\n\n<sub>This was handled automatically, with the help of AI. If something looks wrong, say so here and "
          "it will be looked at again. [How this works]"
          f"(https://github.com/{REPO}/blob/main/.github/PIPELINE.md)</sub>")


def now() -> datetime.datetime:
    return datetime.datetime.now(datetime.timezone.utc)


def allowed_kinds() -> set[str]:
    kinds = set(os.environ.get("AUTOMERGE", "").replace(",", " ").split())
    if kinds - set(KINDS):
        sys.exit(f"AUTOMERGE has unknown kinds: {sorted(kinds - set(KINDS))}")
    return kinds | {"notes"} if kinds else set()


class State:
    """What's known about one open pull request."""

    def __init__(self, data: dict[str, Any], artifacts: pathlib.Path):
        self.data = data
        self.pr = queue.PullRequest(
            number=data["number"], author=data["user"]["login"], head=data["head"]["sha"], title=data["title"],
            created=queue.parse_time(data["created_at"]), labels=[label["name"] for label in data["labels"]],
        )
        self.artifacts = artifacts
        self.statuses = statuses(self.pr.head)
        self.checks: dict[str, Any] | None = None
        self.checking = False
        self.failures = sum(s["context"] == CHECKED and s["state"] == "error" for s in self.statuses)
        self.verdict: dict[str, Any] | None = None
        self.load()

    def latest(self, context: str) -> dict[str, Any] | None:
        return next((s for s in self.statuses if s["context"] == context), None)

    def load(self) -> None:
        checked = self.latest(CHECKED)
        if checked and checked["state"] == "pending":
            age = now() - queue.parse_time(checked["created_at"])
            self.checking = age < datetime.timedelta(hours=CHECK_HOURS)
        elif checked and checked["state"] == "success":
            self.checks = load_artifact(checked["target_url"], f"contribution-{self.pr.number}", "checks.json", self.artifacts)
            if self.checks and self.checks["head"] != self.pr.head:
                self.checks = None
        reviewed = self.latest(REVIEWED)
        if reviewed:
            self.verdict = load_artifact(reviewed["target_url"], "verdicts", f"{self.pr.number}.json", self.artifacts)
            if self.verdict and self.verdict["head"] != self.pr.head:
                self.verdict = None

    def conversation(self) -> Conversation:
        result = Conversation(held=HELD_LABEL in self.pr.labels)
        marker = f"<!-- contribution:ask:{self.pr.head} -->"
        self.comments = api_list(f"issues/{self.pr.number}/comments")
        for comment in self.comments:
            time_ = queue.parse_time(comment["created_at"])
            login = comment["user"]["login"] if comment["user"] else ""
            if login == BOT and marker in comment["body"]:
                result.asked = time_
                result.asks += 1
            elif login == self.pr.author:
                result.replied = time_
        reviewed = self.latest(REVIEWED)
        if reviewed:
            result.reviewed = queue.parse_time(reviewed["created_at"])
        result.approved = is_approved(self.pr.number, self.pr.labels, queue.received_at(self.pr.head))
        return result


def is_approved(number: int, labels: list[str], received: datetime.datetime | None) -> bool:
    """Whether the maintainer has approved this version: added the label
    themselves, after it was pushed."""
    if APPROVED_LABEL not in labels or received is None:
        return False
    events = [e for e in api_list(f"issues/{number}/events")
              if e["event"] == "labeled" and e["label"]["name"] == APPROVED_LABEL]
    return bool(events) and events[-1]["actor"]["login"] == MAINTAINER \
        and queue.parse_time(events[-1]["created_at"]) > received


def load_artifact(url: str | None, name: str, file: str, folder: pathlib.Path) -> dict[str, Any] | None:
    """Read a file from an artifact of a workflow run, given the run's URL."""
    if not url:
        return None
    run = url.rstrip("/").rsplit("/", 1)[-1]
    target = folder / run / name
    if not target.exists():
        try:
            gh("run", "download", run, "--repo", REPO, "--name", name, "--dir", str(target))
        except RuntimeError as e:
            print(f"::warning::{e}")
            return None
    path = target / file
    return json.loads(path.read_text()) if path.is_file() else None


def open_pull_requests(artifacts: pathlib.Path) -> list[State]:
    result = []
    for data in api_list("pulls?state=open&base=main"):
        user = data["user"]
        if data["draft"] or user["type"] == "Bot" or user["login"] == MAINTAINER:
            continue
        git("fetch", "--quiet", "origin", f"pull/{data['number']}/head")
        result.append(State(data, artifacts))
    return result


def find_queue(states: list[State]) -> None:
    """Find when competing certificates were pushed. The others don't need
    looking up."""
    bounds = {s.pr.number: queue.bounds_of(s.pr.head, "HEAD") for s in states}
    for state in states:
        rivals = {b for s in states if s.pr.author.lower() != state.pr.author.lower() for b in bounds[s.pr.number]}
        contested = {b: files for b, files in bounds[state.pr.number].items() if b in rivals}
        queue.find_push_times(state.pr, contested, "HEAD")


def decisions(states: list[State]) -> list[tuple[State, Decision]]:
    find_queue(states)
    # One that needs something fixed doesn't hold up others, unless it's only
    # a conflict
    waiting = [
        s.pr for s in states
        if ASKED_LABEL not in s.pr.labels or (s.checks and "conflicts with `main`" in s.checks["problems"][0]["text"]
                                              if s.checks and s.checks["problems"] else False)
    ]
    result = []
    for state in sorted(states, key=lambda s: queue.received_at(s.pr.head) or s.pr.created):
        decision = decide(state.checks, state.verdict, state.conversation(), queue.waits_for(state.pr, waiting), now())
        if decision.action == "check" and state.checking:
            decision = Decision("none", "being checked")
        elif decision.action == "check" and state.failures >= 2:
            decision = Decision("hold", "Its evidence couldn't be checked automatically: the check ran out of time or "
                                        "memory, or failed for another reason. See the workflow run.")
        result.append((state, decision))
    return result


def plan(todo: pathlib.Path) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        items = []
        for state, decision in decisions(open_pull_requests(pathlib.Path(tmp))):
            if decision.action != "review" or len(items) >= MAX_REVIEWS:
                continue
            items.append({
                "number": state.pr.number,
                "checks": state.checks,
                "pull_request": {
                    "title": state.pr.title, "author": state.pr.author, "description": state.data["body"] or "",
                    "comments": [
                        {"author": c["user"]["login"] if c["user"] else None, "date": c["created_at"], "text": c["body"]}
                        for c in state.comments if not c["body"].startswith("<!-- certificate-check -->")
                    ][-20:],
                },
            })
    todo.write_text(json.dumps(items))
    print(f"{len(items)} to review: {[i['number'] for i in items]}")
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as file:
            file.write(f"count={len(items)}\n")


def plain(text: str) -> str:
    """Text for a comment, limited in length, that can't mention anyone."""
    return shorten(text, 6000).replace("@", "@\u200b")


class Actor:
    """Carries out decisions, or with dry_run only says what they are."""

    def __init__(self, allowed: set[str], dry_run: bool):
        self.allowed = allowed
        self.dry_run = dry_run
        self.log: list[str] = []
        self.merged = 0
        self.started = 0

    def handles(self, state: State) -> bool:
        """Whether to act on a pull request, rather than only report on it."""
        if self.dry_run or not self.allowed:
            return False
        return state.checks is None or set(state.checks["kinds"]) <= self.allowed

    def report(self, state: State, decision: Decision, done: bool) -> None:
        text = " ".join(plain(decision.text).split())
        text = (text[:300] + " …" if len(text) > 300 else text).replace("|", "\\|")
        line = f"| #{state.pr.number} | {decision.action if done else f'({decision.action})'} | {text} |"
        self.log.append(line)
        print(line, flush=True)

    def comment(self, state: State, kind: str, text: str, mention: bool = False) -> None:
        body = f"<!-- contribution:{kind}:{state.pr.head} -->\n{plain(text)}"
        if mention:
            body = body.replace("\n", f"\n@{MAINTAINER} ", 1)
        api(f"issues/{state.pr.number}/comments", "POST", body=body + FOOTER)

    def label(self, state: State, label: str | None) -> None:
        """Set which of the pipeline's labels a pull request has."""
        for other in (HELD_LABEL, ASKED_LABEL):
            if other != label and other in state.pr.labels:
                api(f"issues/{state.pr.number}/labels/{other.replace(' ', '%20')}", "DELETE")
        if label and label not in state.pr.labels:
            api(f"issues/{state.pr.number}/labels", "POST", labels=[label])

    def act(self, state: State, decision: Decision) -> None:
        if decision.action == "check":
            # Checking has no effect that anyone sees, so do it in test mode too
            if not self.dry_run and self.started < MAX_CHECKS:
                gh("workflow", "run", "verify-pr.yml", "--repo", REPO, "-f", f"number={state.pr.number}")
                self.started += 1
            return self.report(state, decision, not self.dry_run)
        done = self.handles(state)
        if done and decision.action == "merge":
            decision = self.merge(state, decision)
            # The same thing can stop it on every run, so only ask once
            if decision.action == "ask":
                decision = ask(decision.text, state.conversation(), now())
        if done and decision.action == "ask":
            self.comment(state, "ask", decision.text)
            self.label(state, ASKED_LABEL)
        elif done and decision.action == "hold":
            self.comment(state, "hold", f"This one is for you to look at.\n\n{decision.text}", mention=True)
            self.label(state, HELD_LABEL)
        elif done and decision.action == "close":
            self.comment(state, "close", f"Thanks for this. {decision.text}")
            api(f"pulls/{state.pr.number}", "PATCH", state="closed")
        elif done and decision.action in ("review", "wait", "merge") and ASKED_LABEL in state.pr.labels:
            self.label(state, None)
        self.report(state, decision, done)

    def merge(self, state: State, decision: Decision) -> Decision:
        """Merge a pull request, after checking it again as merged into main
        as it is now. Returns what was done instead, if it can't be."""
        assert state.checks is not None
        build = self.build_status(state)
        if build == "failure":
            return Decision("ask", "The site's `build` check failed on this pull request. Its log says why: see the "
                                   "checks below. It may help to merge `main` into your branch first.")
        if build != "success":
            return Decision("wait", f"for the build check ({build})")

        git("fetch", "--quiet", "origin", "main")
        main = git("rev-parse", "origin/main").strip()
        if git("diff", "--name-only", state.checks["checker"], main, "--", *CHECKER_PATHS).strip():
            return self.check_again(state, "the checkers have changed")
        here = pathlib.Path.cwd()
        with tempfile.TemporaryDirectory() as tmp:
            base, merged = (pathlib.Path(tmp).resolve() / name for name in ("base", "merged"))
            try:
                git("worktree", "add", "--detach", str(base), main)
                conflicts = merge_commit(here, merged, main, state.pr.head)
                if conflicts:
                    return Decision("ask", conflict_message(conflicts))
                problem = self.check_merged(state, base, merged)
                if problem:
                    return problem
            finally:
                os.chdir(here)
                for tree in (base, merged):
                    git("worktree", "remove", "--force", str(tree), check=False)
        api(f"pulls/{state.pr.number}/merge", "PUT", sha=state.pr.head, merge_method="squash",
            commit_title=f"{state.pr.title} (#{state.pr.number})")
        self.merged += 1
        # Its own comment only if there's something to say: GitHub already
        # tells the contributor that it was merged
        if decision.comment:
            self.comment(state, "merge", f"Thanks, merged. {decision.comment}")
        self.label(state, None)
        return decision

    def check_merged(self, state: State, base: pathlib.Path, merged: pathlib.Path) -> Decision | None:
        assert state.checks is not None
        facts = check_rules(base, merged, state.pr.author, approved=state.checks["approved"])
        # The dates were checked when it was received, but not against that here
        for problem in facts.problems:
            return Decision(problem.action, problem.text)
        errors = structure_errors(merged, [c["path"] for c in facts.certificates.values()])
        if errors:
            return Decision("ask", "The certificate check fails now that other pull requests have been merged:\n\n"
                                   f"```\n{shorten(errors)}\n```\n\nIf a certificate has been overtaken by a stronger "
                                   "one, please leave it out.")
        for cert_id, cert in to_verify(base, merged).items():
            if state.checks["verified"].get(cert_id) != evidence_hash(cert):
                return self.check_again(state, f"the evidence of {cert_id} isn't what was checked")
        build = subprocess.run(
            ["sh", "scripts/build.sh", "check"], cwd=merged, env=clean_environment(), capture_output=True, text=True
        )
        if build.returncode != 0:
            return Decision("ask", "The data doesn't pass the site's checks once this is merged into `main`:\n\n"
                                   f"```\n{(build.stdout + build.stderr).strip()[-1500:]}\n```")
        return None

    def check_again(self, state: State, why: str) -> Decision:
        gh("workflow", "run", "verify-pr.yml", "--repo", REPO, "-f", f"number={state.pr.number}")
        return Decision("wait", f"to be checked again: {why}")

    def build_status(self, state: State) -> str:
        """How the required `build` check went. If it's waiting for approval
        to run, as for a first-time contributor, approve it. That's safe: the
        rules have passed, so the pull request doesn't change what runs."""
        runs = api(f"commits/{state.pr.head}/check-runs?check_name=build&filter=latest")["check_runs"]
        runs = [r for r in runs if r["app"]["slug"] == "github-actions"]
        if runs:
            latest = max(runs, key=lambda r: r["id"])
            return latest["conclusion"] or "running"
        waiting = api(f"actions/runs?head_sha={state.pr.head}&status=action_required")["workflow_runs"]
        for run in waiting:
            api(f"actions/runs/{run['id']}/approve", "POST")
        return "started" if waiting else "not run"


def record_verdicts(folder: pathlib.Path, states: list[State]) -> None:
    """Note the new verdicts on the commits they're about."""
    for state in states:
        path = folder / f"{state.pr.number}.json"
        if not path.is_file():
            continue
        verdict = json.loads(path.read_text())
        if verdict["head"] == state.pr.head and verdict["decision"] in ("merge", "ask", "hold"):
            set_status(state.pr.head, REVIEWED, "success", "Reviewed", run_url())
            state.verdict = verdict
            state.statuses = statuses(state.pr.head)


def record_verifications(artifacts: pathlib.Path) -> bool:
    """Add recently merged certificates that passed their check to the
    manifest, in a pull request of its own. Finds them from what's on main, so
    that it makes up for a run that was cut off."""
    git("fetch", "--quiet", "origin", "main")
    git("switch", "--quiet", "--detach", "origin/main")
    manifest = load_manifest()
    pending = {
        cert_id: evidence_hash(cert) for cert_id, cert in load_certificates().items()
        if certificate_status(cert, manifest) in ("pending", "stale")
    }
    if not pending:
        return False
    recent = json.loads(gh("pr", "list", "--repo", REPO, "--state", "merged", "--base", "main", "--limit", "60",
                           "--json", "number,headRefOid"))
    added, numbers = 0, []
    for pr in recent:
        checked = next((s for s in statuses(pr["headRefOid"]) if s["context"] == CHECKED and s["state"] == "success"), None)
        if checked is None:
            continue
        checks = load_artifact(checked["target_url"], f"contribution-{pr['number']}", "checks.json", artifacts)
        passed = [i for i, digest in (checks["verified"] if checks else {}).items() if pending.get(i) == digest]
        for cert_id in passed:
            manifest[cert_id] = {
                "sha256": pending.pop(cert_id), "checker": checks["checker"], "verified_by": BOT,
                "date": checks["date"], "run": checked["target_url"],
            }
        if passed:
            added += len(passed)
            numbers.append(pr["number"])
    if pending:
        print(f"::warning::{len(pending)} certificates on main await verification: {sorted(pending)[:20]}")
    if not added:
        return False
    write_manifest(manifest)
    branch = f"verified/{os.environ.get('GITHUB_RUN_ID', int(time.time()))}"
    git("switch", "--quiet", "-c", branch)
    git("-c", f"user.name={BOT}", "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
        "commit", "--quiet", "-am", f"Record the verification of {added} certificates")
    subprocess.run(["gh", "auth", "setup-git"], check=True)
    git("push", "--quiet", "origin", branch)
    title = f"Record the verification of {added} certificate{'s' if added != 1 else ''}"
    body = "The certificates from " + ", ".join(f"#{n}" for n in numbers) + " passed their checks."
    url = gh("pr", "create", "--repo", REPO, "--base", "main", "--head", branch, "--title", title, "--body", body).strip()
    # A pull request opened by a workflow doesn't start others, so start the
    # required check
    run_site(branch, wait=True)
    gh("pr", "merge", url, "--repo", REPO, "--squash", "--delete-branch")
    return True


def run_site(ref: str, wait: bool = False) -> None:
    """Start the Site workflow, which builds the site, and publishes it if ref
    is main. A push by a workflow doesn't start it."""
    gh("workflow", "run", "site.yml", "--repo", REPO, "--ref", ref)
    if not wait:
        return
    deadline = time.monotonic() + 20 * 60
    while time.monotonic() < deadline:
        time.sleep(15)
        runs = json.loads(gh("run", "list", "--repo", REPO, "--workflow", "site.yml", "--branch", ref,
                             "--event", "workflow_dispatch",
                             "--json", "status,conclusion"))
        if runs and runs[0]["status"] == "completed":
            if runs[0]["conclusion"] != "success":
                raise RuntimeError(f"the site doesn't build on {ref}")
            return
    raise RuntimeError(f"the build of {ref} took too long")


def run(verdicts: pathlib.Path, dry_run: bool) -> None:
    actor = Actor(allowed_kinds(), dry_run)
    failed = False
    with tempfile.TemporaryDirectory() as tmp:
        artifacts = pathlib.Path(tmp).resolve()
        states = open_pull_requests(artifacts)
        if not dry_run:
            record_verdicts(verdicts, states)
        if actor.allowed and not dry_run:
            for name, (color, description) in LABELS.items():
                gh("label", "create", name, "--repo", REPO, "--force", "--color", color, "--description", description)
        for state, decision in decisions(states):
            try:
                actor.act(state, decision)
            except (RuntimeError, subprocess.SubprocessError, OSError) as e:
                failed = True
                print(f"::error::#{state.pr.number}: {e}")
                actor.report(state, Decision("error", str(e)), True)
        if actor.allowed and not dry_run:
            recorded = record_verifications(artifacts)
            if actor.merged or recorded:
                run_site("main")
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        mode = f"handling {', '.join(sorted(actor.allowed))}" if actor.allowed else "test mode, so nothing was done"
        with open(summary, "a") as file:
            file.write(f"### Pull requests ({mode})\n\nIn brackets: what would have been done.\n\n"
                       "| Pull request | Action | Why |\n| --- | --- | --- |\n" + "\n".join(actor.log) + "\n")
    if failed:
        sys.exit(1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    plan_parser = commands.add_parser("plan")
    plan_parser.add_argument("--todo", type=pathlib.Path, required=True)
    run_parser = commands.add_parser("run")
    run_parser.add_argument("--verdicts", type=pathlib.Path, required=True)
    run_parser.add_argument("--dry-run", action="store_true", help="only say what would be done")
    args = parser.parse_args()
    if args.command == "plan":
        plan(args.todo)
    else:
        run(args.verdicts, args.dry_run)


if __name__ == "__main__":
    main()
