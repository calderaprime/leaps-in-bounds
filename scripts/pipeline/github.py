"""Calls to the GitHub API, through the gh command line, and git."""

import json
import os
import pathlib
import subprocess
from typing import Any

REPO = os.environ.get("GITHUB_REPOSITORY", "daniel-munro/leaps-in-bounds")
MAINTAINER = "daniel-munro"
BOT = "github-actions[bot]"


def git(*args: str, cwd: str | pathlib.Path = ".", check: bool = True) -> str:
    return subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True, check=check).stdout


def merge_commit(repo: pathlib.Path, worktree: pathlib.Path, base: str, head: str) -> list[str]:
    """Merge a commit into another in a new worktree, returning the files that
    conflict, if any. The merge is committed, but not on any branch."""
    if worktree.exists():
        git("worktree", "remove", "--force", str(worktree), cwd=repo, check=False)
    git("worktree", "add", "--force", "--detach", str(worktree), base, cwd=repo)
    identity = ["-c", "user.name=merge", "-c", "user.email=merge@localhost", "-c", "core.hooksPath=/dev/null"]
    result = subprocess.run(
        ["git", *identity, "merge", "--no-edit", "--no-ff", head], cwd=worktree, capture_output=True, text=True
    )
    if result.returncode == 0:
        return []
    conflicts = git("diff", "--name-only", "--diff-filter=U", cwd=worktree).split("\n")
    git("merge", "--abort", cwd=worktree, check=False)
    if not any(conflicts):
        raise RuntimeError(f"couldn't merge {head}: {result.stderr.strip() or result.stdout.strip()}")
    return [c for c in conflicts if c]


def conflict_message(files: list[str]) -> str:
    shown = ", ".join(f"`{f}`" for f in files[:5])
    return (f"It conflicts with `main` in {shown}. Please merge `main` into your branch and resolve this. "
            "That doesn't affect your place in line, as long as you merge rather than rebase and the certificates "
            "stay the same.")


def gh(*args: str, stdin: str | None = None) -> str:
    result = subprocess.run(["gh", *args], input=stdin, capture_output=True, text=True)
    if result.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args[:4])} failed: {result.stderr.strip()}")
    return result.stdout


def api(path: str, method: str = "GET", **fields: Any) -> Any:
    """Call the REST API on this repository. Fields are sent as JSON."""
    args = ["api", f"repos/{REPO}/{path}", "--method", method]
    if fields:
        out = gh(*args, "--input", "-", stdin=json.dumps(fields))
    else:
        out = gh(*args)
    return json.loads(out) if out.strip() else None


def api_list(path: str) -> list[Any]:
    """All pages of a REST API list."""
    joiner = "&" if "?" in path else "?"
    out = gh("api", f"repos/{REPO}/{path}{joiner}per_page=100", "--paginate", "--slurp")
    return [item for page in json.loads(out) for item in page]


def statuses(sha: str) -> list[dict[str, Any]]:
    """The commit statuses set by this repository's workflows, newest first.
    Only someone with write access can set one, not a pull request's author."""
    return [s for s in api_list(f"commits/{sha}/statuses") if s["creator"] and s["creator"]["login"] == BOT]


def set_status(sha: str, context: str, state: str, description: str, url: str | None = None) -> None:
    fields = {"state": state, "context": context, "description": description[:140]}
    if url:
        fields["target_url"] = url
    api(f"statuses/{sha}", "POST", **fields)


def run_url() -> str | None:
    if "GITHUB_RUN_ID" not in os.environ:
        return None
    return f"https://github.com/{REPO}/actions/runs/{os.environ['GITHUB_RUN_ID']}"
