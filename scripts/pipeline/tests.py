"""Tests of the pull request pipeline that need no network.

Usage: PYTHONPATH=scripts python -m unittest pipeline.tests
"""

import datetime
import os
import pathlib
import subprocess
import tempfile
import unittest
from unittest import mock

from . import act, queue
from .decide import MAX_ASKS, Conversation, Decision, decide
from .github import git, merge_commit
from .queue import PullRequest, waits_for
from .review import shorten_diff
from .rules import check_rules

UTC = datetime.timezone.utc
NOW = datetime.datetime(2026, 12, 23, 12, tzinfo=UTC)
DAY = datetime.timedelta(days=1)
CERT = """\
constant: {constant}
bound: lower
value: {value}
kind: witness
witness: {{format: graph6, data: 'A_'}}
submitted_by: {by}
date: {date}
{extra}"""


def checks(outcome="pass", text="", kinds=("witness",), approved=False):
    problems = [] if outcome == "pass" else [{"action": outcome, "text": text}]
    return {"outcome": outcome, "problems": problems, "kinds": list(kinds), "approved": approved}


def verdict(decision):
    return {"decision": decision, "summary": "s", "comment": "c", "maintainer_note": "n"}


class Decide(unittest.TestCase):
    def action(self, checks, verdict=None, waiting=(), **conversation):
        return decide(checks, verdict, Conversation(**conversation), list(waiting), NOW).action

    def test_steps(self):
        self.assertEqual(self.action(None), "check")
        self.assertEqual(self.action(checks()), "review")
        self.assertEqual(self.action(checks(), verdict("merge")), "merge")
        self.assertEqual(self.action(checks(), verdict("merge"), waiting=[3]), "wait")
        self.assertEqual(self.action(checks(kinds=()), verdict("merge")), "hold")

    def test_failed_checks_never_merge(self):
        for outcome in ("ask", "hold", "close"):
            self.assertEqual(self.action(checks(outcome), verdict("merge")), outcome)
            self.assertEqual(self.action(checks(outcome, approved=True), verdict("merge"), approved=True), outcome)

    def test_held(self):
        self.assertEqual(self.action(checks(), verdict("merge"), held=True), "none")
        self.assertEqual(self.action(checks(), verdict("hold")), "hold")
        self.assertEqual(self.action(checks("hold"), held=True, approved=True), "check")
        self.assertEqual(self.action(checks(approved=True), verdict("hold"), held=True, approved=True), "merge")

    def test_asking(self):
        self.assertEqual(self.action(checks("ask"), asked=NOW - DAY), "none")
        self.assertEqual(self.action(checks("ask"), asked=NOW - 15 * DAY), "close")
        self.assertEqual(self.action(checks("ask"), asked=NOW - 2 * DAY, replied=NOW - DAY), "hold")
        # A reply to the reviewer gets another review, up to a point
        reply = dict(asked=NOW - 2 * DAY, replied=NOW - DAY, reviewed=NOW - 2 * DAY)
        self.assertEqual(self.action(checks(), verdict("ask"), **reply), "review")
        self.assertEqual(self.action(checks(), verdict("ask"), asks=3, **reply), "hold")
        self.assertEqual(self.action(checks(), verdict("ask"), **{**reply, "reviewed": NOW}), "ask")


class Act(unittest.TestCase):
    def test_asks_once_when_merging(self):
        """Something that stops a merge is asked about once, not on every run."""
        def outcome(**conversation):
            state = mock.Mock(checks={"kinds": ["witness"]})
            state.pr = PullRequest(number=1, author="a", head="h", title="t", created=NOW, labels=[])
            state.conversation.return_value = Conversation(**conversation)
            actor = act.Actor({"witness"}, dry_run=False)
            with mock.patch.object(actor, "merge", return_value=Decision("ask", "It conflicts")), \
                    mock.patch.object(actor, "comment") as comment, mock.patch.object(actor, "label"), \
                    mock.patch.object(act, "now", return_value=NOW):
                actor.act(state, Decision("merge"))
            return [call.args[1] for call in comment.call_args_list]

        hour = datetime.timedelta(hours=1)
        self.assertEqual(outcome(), ["ask"])
        self.assertEqual(outcome(asked=NOW - hour, asks=1), [])
        self.assertEqual(outcome(asked=NOW - 2 * hour, asks=1, replied=NOW - hour), ["ask"])
        self.assertEqual(outcome(asked=NOW - 2 * hour, asks=MAX_ASKS, replied=NOW - hour), ["hold"])


class Queue(unittest.TestCase):
    def test_received(self):
        """The earliest record of a version counts, whichever kind it is."""
        def received(builds, noted):
            queue.received_at.cache_clear()
            runs = {"workflow_runs": [{"created_at": t} for t in builds]}
            marks = [{"context": c, "created_at": t} for c, t in noted]
            with mock.patch.object(queue, "api", return_value=runs), \
                    mock.patch.object(queue, "statuses", return_value=marks):
                result = queue.received_at("sha")
            queue.received_at.cache_clear()
            return result and result.strftime("%H:%M")

        noted = [("contribution/received", "2026-12-01T10:30:00Z"), ("contribution/checked", "2026-12-01T08:00:00Z")]
        self.assertEqual(received(["2026-12-01T10:05:00Z", "2026-12-01T10:00:00Z"], noted), "10:00")
        self.assertEqual(received([], noted), "10:30")
        self.assertIsNone(received([], []))

    def test_order(self):
        bound = ("ramsey-4-6", "lower")
        first = PullRequest(9, "ann", "a", "", NOW, pushed={bound: NOW - DAY})
        second = PullRequest(8, "bob", "b", "", NOW - DAY, pushed={bound: NOW})
        same_author = PullRequest(7, "Bob", "c", "", NOW, pushed={bound: NOW - 2 * DAY})
        other_side = PullRequest(6, "cat", "d", "", NOW, pushed={("ramsey-4-6", "upper"): NOW - 3 * DAY})
        everyone = [first, second, same_author, other_side]
        self.assertEqual(waits_for(second, everyone), [9])
        self.assertEqual(waits_for(first, everyone), [7])
        self.assertEqual(waits_for(other_side, everyone), [])


class Rules(unittest.TestCase):
    """Each test commits a change on top of a small repository, merges it, and
    applies the rules."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = pathlib.Path(tmp.name).resolve()
        self.repo = self.tmp / "repo"
        root = pathlib.Path(__file__).resolve().parents[2]
        self.write("constants/families.yml", (root / "constants/families.yml").read_text())
        self.write("certificates/ramsey/ramsey-3-3-lower-6.yml", self.cert("ramsey-3-3", 6, by="someone"))
        self.write("certificates/verified.yml", "")
        self.write("literature/sources.yml", "")
        self.write("scripts/x.py", "")
        self.git("init", "-q", "-b", "main")
        self.commit()

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *args], cwd=self.repo, check=True,
                       capture_output=True)

    def write(self, path, text):
        file = self.repo / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "x")

    def cert(self, constant, value, by="Ann", date="2026-12-23", extra=""):
        return CERT.format(constant=constant, value=value, by=by, date=date, extra=extra)

    def apply(self, files, approved=False):
        self.git("switch", "-q", "-C", "change", "main")
        for path, text in files.items():
            if text is None:
                (self.repo / path).unlink()
            elif isinstance(text, pathlib.Path):
                (self.repo / path).symlink_to(text)
            else:
                self.write(path, text)
        self.commit()
        head = git("rev-parse", "HEAD", cwd=self.repo).strip()
        self.git("switch", "-q", "main")
        merged = self.tmp / "merged"
        self.assertEqual(merge_commit(self.repo, merged, "main", head), [])
        facts = check_rules(self.repo, merged, "ann", NOW, approved)
        return sorted({p.action for p in facts.problems}), facts

    def test_good_certificate(self):
        actions, facts = self.apply({"certificates/ramsey/ramsey-3-4-lower-9.yml": self.cert("ramsey-3-4", 9),
                                     "notes/ramsey.md": "x"})
        self.assertEqual((actions, facts.kinds), ([], ["notes", "witness"]))

    def test_other_files(self):
        for path in ["scripts/x.py", "scripts/certificates/families/ramsey.py", ".github/workflows/a.yml", "AGENTS.md",
                     ".gitattributes", "certificates/.gitattributes", "certificates/new-family/a.yml", "CLAUDE.md",
                     ".claude/settings.json", "certificates/ramsey/sub/a.yml", "constants/families.yml", "notes/a/b.md",
                     "formal/LeapsInBounds/Statements/Ramsey.lean", "formal/lakefile.toml", "literature/README.md"]:
            with self.subTest(path):
                self.assertEqual(self.apply({path: "changed"}, approved=True)[0], ["hold"])

    def test_link(self):
        path = "certificates/ramsey/a.g6"
        self.assertEqual(self.apply({path: pathlib.Path("/etc/passwd")}, approved=True)[0], ["hold"])

    def test_manifest_and_research(self):
        self.assertEqual(self.apply({"certificates/verified.yml": "a: 1"})[0], ["ask"])
        self.assertEqual(self.apply({"scripts/research/a.py": "x"})[0], ["ask"])

    def test_wrong_details(self):
        path = "certificates/ramsey/ramsey-3-4-lower-9.yml"
        for changed in [dict(by="bob"), dict(date="2026-11-01"), dict(date="2999-01-01"), dict(date="soon")]:
            with self.subTest(changed):
                self.assertEqual(self.apply({path: self.cert("ramsey-3-4", 9, **changed)})[0], ["ask"])
        self.assertEqual(self.apply({path: "- not\n- a certificate\n"})[0], ["ask"])
        outside = self.cert("ramsey-3-4", 9).replace("data: 'A_'", "file: ../../../etc/passwd")
        self.assertEqual(self.apply({path: outside})[0], ["ask"])

    def test_out_of_range(self):
        outside = {"certificates/ramsey/ramsey-90-91-lower-9.yml": self.cert("ramsey-90-91", 9)}
        inside = {"certificates/ramsey/ramsey-3-4-lower-9.yml": self.cert("ramsey-3-4", 9)}
        self.assertEqual(self.apply(outside)[0], ["close"])
        self.assertEqual(self.apply({**outside, **inside})[0], ["ask"])

    def test_needs_approval(self):
        attested = {"certificates/ramsey/ramsey-3-4-lower-9.yml": self.cert("ramsey-3-4", 9, extra="attestation: {}\n")}
        removal = {"certificates/ramsey/ramsey-3-3-lower-6.yml": None, "notes/ramsey.md": "x"}
        for files in (attested, removal):
            self.assertEqual(self.apply(files)[0], ["hold"])
            self.assertEqual(self.apply(files, approved=True)[0], [])

    def test_conflict(self):
        self.git("switch", "-q", "-c", "other")
        self.write("scripts/x.py", "one")
        self.commit()
        self.git("switch", "-q", "main")
        self.write("scripts/x.py", "two")
        self.commit()
        self.assertEqual(merge_commit(self.repo, self.tmp / "merged", "main", "other"), ["scripts/x.py"])


class Review(unittest.TestCase):
    def test_shorten_diff(self):
        diff = "diff --git a/w b/w\n+" + "x" * 50_000 + "\ndiff --git a/n b/n\n+short\n"
        shown = shorten_diff(diff)
        self.assertLess(len(shown), 3000)
        self.assertIn("+short", shown)


if __name__ == "__main__":
    unittest.main()
