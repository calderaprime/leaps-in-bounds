"""Post a summary of the last week's automatic handling for the maintainer, as
a comment on an issue kept for that.

Usage: PYTHONPATH=scripts python -m pipeline.weekly [--dry-run]
"""

import argparse
import datetime
import json

from .act import ASKED_LABEL, HELD_LABEL, plain
from .github import MAINTAINER, REPO, api, gh

TITLE = "Weekly summary of automatically handled pull requests"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dry-run", action="store_true", help="print it instead of posting it")
    args = parser.parse_args()
    since = (datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(days=7)).date().isoformat()

    def search(query: str) -> list[dict]:
        return json.loads(gh("pr", "list", "--repo", REPO, "--state", "all", "--limit", "300", "--search", query,
                             "--json", "number,title,author,mergedBy,state,labels"))

    merged = [p for p in search(f"is:merged merged:>={since}") if p["mergedBy"] and "github-actions" in p["mergedBy"]["login"]
              and "github-actions" not in p["author"]["login"]]
    waiting = search(f'is:open label:"{HELD_LABEL}"')
    asked = search(f'is:open label:"{ASKED_LABEL}"')
    lines = []
    for heading, prs in [("Merged automatically", merged), ("Waiting for you", waiting), ("Waiting for the contributor", asked)]:
        lines += [f"### {heading} ({len(prs)})", ""]
        lines += [f"- #{p['number']} {plain(p['title'])}, by `{p['author']['login']}`" for p in prs] or ["None."]
        lines.append("")
    body = f"@{MAINTAINER} the week since {since}:\n\n" + "\n".join(lines)
    if args.dry_run:
        return print(body)
    if not merged and not waiting and not asked:
        return
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--state", "open", "--author", "app/github-actions", "--limit", "20",
                           "--json", "number,title"))
    number = next((i["number"] for i in issues if i["title"] == TITLE), None)
    if number is None:
        number = api("issues", "POST", title=TITLE, body="A summary is posted here each week. See "
                     f"https://github.com/{REPO}/blob/main/.github/PIPELINE.md")["number"]
    api(f"issues/{number}/comments", "POST", body=body[:60000])


if __name__ == "__main__":
    main()
