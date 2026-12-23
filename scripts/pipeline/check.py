"""Check one pull request: apply the rules, then verify its evidence.

Usage, from a checkout of the main branch:
    PYTHONPATH=scripts python -m pipeline.check --head SHA --author USER --worktree DIR
        [--received TIME] [--approved] [--jobs N] [--no-verify] [--output FILE]

Merges the commit SHA, which must have been fetched, into the current commit
in a new worktree at DIR, and compares the two. Writes what it found as JSON: the outcome
(pass, ask, hold or close) with the reasons, and the hash of each piece of
evidence that passed. Evidence is only checked if the rules pass.
"""

import argparse
import datetime
import json
import os
import pathlib
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from typing import Any

from certificates import CertificateError, certificate_status, check_lean, evidence_hash, load_certificates, load_manifest
from verify_certificates import run_witness

from .github import conflict_message, git, merge_commit
from .rules import Facts, check_rules, shorten

SCRIPTS = pathlib.Path(__file__).resolve().parent.parent


def clean_environment() -> dict[str, str]:
    """The environment without tokens, for programs that read the
    submission."""
    return {k: v for k, v in os.environ.items() if "TOKEN" not in k and "SECRET" not in k}


def structure_errors(tree: pathlib.Path, new: list[str]) -> str | None:
    """Run check_certificates.py on a checkout, returning its errors."""
    result = subprocess.run(
        [sys.executable, str(SCRIPTS / "check_certificates.py"), "--allow-pending", "--new", *new],
        cwd=tree, env=clean_environment(), capture_output=True, text=True,
    )
    if result.returncode == 0:
        return None
    output = result.stdout + result.stderr
    return output.split("\nErrors:\n")[-1].strip() if "\nErrors:\n" in output else output.strip()[-1500:]


def to_verify(base: pathlib.Path, merged: pathlib.Path) -> dict[str, dict[str, Any]]:
    """The certificates whose evidence the pull request adds or changes,
    including ones that use a file it changes, but not ones that already await
    verification on main."""
    os.chdir(base)
    manifest = load_manifest()
    before = {cert_id: evidence_hash(cert) for cert_id, cert in load_certificates().items()
              if certificate_status(cert, manifest) in ("pending", "stale")}
    os.chdir(merged)
    return {cert_id: cert for cert_id, cert in load_certificates().items()
            if certificate_status(cert, manifest) in ("pending", "stale") and before.get(cert_id) != evidence_hash(cert)}


def verify(certificates: dict[str, dict[str, Any]], jobs: int) -> tuple[dict[str, str], dict[str, str], list[str]]:
    """Check evidence, from the current directory. Returns the hashes of what
    passed, the errors of what failed, and any warnings."""
    before = {cert_id: evidence_hash(cert) for cert_id, cert in certificates.items()}
    failed: dict[str, str] = {}
    warnings: list[str] = []
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        witnesses = [c for c in certificates.values() if c["kind"] == "witness"]
        for cert_id, error, cert_warnings, seconds in pool.map(run_witness, witnesses):
            print(f"{'FAILED' if error else 'ok':7} {cert_id} ({seconds:.1f}s)", flush=True)
            if error:
                failed[cert_id] = error
            warnings += [f"{cert_id}: {w}" for w in cert_warnings]
    proofs = [c for c in certificates.values() if c["kind"] == "lean"]
    if proofs:
        start = time.monotonic()
        failed |= check_lean(proofs)
        print(f"Checked {len(proofs)} Lean proofs ({time.monotonic() - start:.1f}s)", flush=True)
    for cert_id, cert in certificates.items():
        if evidence_hash(cert) != before[cert_id]:
            failed[cert_id] = "its evidence changed while it was being checked"
    return {k: v for k, v in before.items() if k not in failed}, failed, warnings


def check(
    base: pathlib.Path, merged: pathlib.Path, author: str, received: datetime.datetime | None, jobs: int,
    evidence: bool = True, approved: bool = False,
) -> tuple[Facts, dict[str, str], list[str]]:
    facts = check_rules(base, merged, author, received, approved)
    new = [c["path"] for c in facts.certificates.values()]
    if any(p.action != "ask" for p in facts.problems):
        return facts, {}, []
    errors = structure_errors(merged, new)
    if errors:
        if structure_errors(base, []):
            raise RuntimeError("the certificates on main don't pass their checks")
        facts.add("ask", f"The certificate check failed:\n\n```\n{shorten(errors)}\n```")
    if facts.problems or not evidence:
        return facts, {}, []
    certificates = to_verify(base, merged)
    if any(c["kind"] == "lean" for c in certificates.values()):
        prepare_lean(base, merged)
    verified, failed, warnings = verify(certificates, jobs)
    for cert_id, error in failed.items():
        # Out of time or without a tool isn't the contributor's to fix
        ours = "needs a sandbox" in error or "took more than" in error
        facts.add("hold" if ours else "ask", f"`{cert_id}` didn't pass its check:\n\n```\n{shorten(error)}\n```")
    return facts, verified, warnings


def outcome(facts: Facts) -> str:
    actions = {p.action for p in facts.problems}
    return next((a for a in ("hold", "close", "ask") if a in actions), "pass")


def prepare_lean(base: pathlib.Path, merged: pathlib.Path) -> None:
    """Give a new worktree the compiled Mathlib, fetched by the main branch's
    own copy of the project."""
    if (merged / "formal/.lake").exists():
        return
    if not (base / "formal/.lake/build").exists():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=base / "formal", check=True)
    (base / "formal/.lake").rename(merged / "formal/.lake")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--head", required=True, help="commit of the pull request to check")
    parser.add_argument("--author", required=True)
    parser.add_argument("--worktree", type=pathlib.Path, required=True)
    parser.add_argument("--received", type=datetime.datetime.fromisoformat)
    parser.add_argument("--approved", action="store_true", help="a maintainer has approved this version")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--no-verify", action="store_true", help="apply the rules only")
    parser.add_argument("--output", type=pathlib.Path)
    args = parser.parse_args()
    base, merged = pathlib.Path.cwd(), args.worktree.resolve()
    output = args.output.resolve() if args.output else None
    if SCRIPTS != base / "scripts":
        sys.exit("Run this from the top of the checkout it belongs to")
    checker = git("rev-parse", "HEAD").strip()
    conflicts = merge_commit(base, merged, checker, args.head)
    verified: dict[str, str] = {}
    warnings: list[str] = []
    if conflicts:
        facts = Facts()
        facts.add("ask", conflict_message(conflicts))
    else:
        facts, verified, warnings = check(base, merged, args.author, args.received, args.jobs, not args.no_verify, args.approved)
    result = {
        "head": args.head,
        "checker": checker,
        "outcome": outcome(facts),
        **facts.to_json(),
        "verified": verified,
        "warnings": warnings,
        "date": datetime.datetime.now(datetime.timezone.utc).date().isoformat(),
    }
    if output:
        output.write_text(json.dumps(result, indent=1))
    print(f"Outcome: {result['outcome']}; {len(verified)} certificates verified")
    for problem in facts.problems:
        print(f"- {problem.action}: {problem.text}")


if __name__ == "__main__":
    main()
