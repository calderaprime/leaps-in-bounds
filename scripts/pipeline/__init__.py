"""Handle contributors' pull requests automatically: check, review and merge.

See .github/PIPELINE.md for how the parts fit together. In short:

- rules: what a pull request may change, checked without running any of it
- check: apply the rules, then verify the evidence; used by verify-pr.yml
- queue: the order pull requests were pushed in, and which ones compete
- decide: what to do with a pull request, given its checks and review
- review: prepare the reviewer's input, and read its verdict
- act: carry the decisions out; used by handle-prs.yml
- github: calls to the GitHub API, and git

Everything here runs from the main branch. A pull request's files are only
ever read as data, or run in the sandbox (certificates/sandbox.py).
"""
