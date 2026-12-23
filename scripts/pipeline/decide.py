"""Decide what to do with a pull request, given what's known about it.

This has no side effects, so that it can be tested: act.py gathers the facts
and carries out the decision.
"""

import datetime
from dataclasses import dataclass
from typing import Any, Mapping

# How long to wait for a contributor to answer before closing
PATIENCE = datetime.timedelta(days=14)
# How many times to ask about the same version of a pull request before
# leaving the conversation to the maintainer
MAX_ASKS = 3


@dataclass
class Decision:
    # check, review, merge, wait, ask, hold, close or none
    action: str
    # For ask and close, what to tell the contributor. For hold, what the
    # maintainer has to decide. For the others, only for the log.
    text: str = ""
    # For merge, something the contributor should know
    comment: str = ""


@dataclass
class Conversation:
    """What has been said on a pull request since its last push."""
    asked: datetime.datetime | None = None    # when the pipeline last asked for something
    asks: int = 0
    replied: datetime.datetime | None = None  # when its author last commented
    held: bool = False                        # waiting for the maintainer
    reviewed: datetime.datetime | None = None
    approved: bool = False                    # the maintainer has approved this version


def decide(
    checks: Mapping[str, Any] | None,
    verdict: Mapping[str, Any] | None,
    conversation: Conversation,
    waiting_for: list[int],
    now: datetime.datetime,
) -> Decision:
    if conversation.held and not conversation.approved:
        return Decision("none", "waiting for the maintainer")
    if checks is None or (conversation.approved and not checks["approved"]):
        return Decision("check")
    reasons = "\n\n".join(p["text"] for p in checks["problems"] if p["action"] == checks["outcome"])
    replied = conversation.replied is not None and conversation.asked is not None \
        and conversation.replied > conversation.asked

    if checks["outcome"] == "hold":
        return Decision("hold", reasons)
    if checks["outcome"] == "close":
        return Decision("close", reasons)
    if checks["outcome"] == "ask":
        if replied:
            return Decision("hold", "The contributor replied instead of pushing a fix for this:\n\n" + reasons)
        return ask(reasons, conversation, now)
    if not checks["kinds"]:
        return Decision("hold", "It only removes files.")

    # Review again if the contributor has answered the last one
    if verdict is None or (replied and conversation.reviewed is not None
                           and conversation.replied > conversation.reviewed):
        if conversation.asks >= MAX_ASKS:
            return Decision("hold", "The conversation has gone on for a while without settling.")
        return Decision("review")
    if verdict["decision"] == "hold" and not conversation.approved:
        return Decision("hold", verdict["maintainer_note"] or verdict["summary"])
    if verdict["decision"] == "ask":
        return ask(verdict["comment"] or verdict["summary"], conversation, now)
    if waiting_for:
        return Decision("wait", "for " + ", ".join(f"#{n}" for n in waiting_for) + ", pushed earlier for the same bound")
    return Decision("merge", verdict["summary"], verdict["comment"] if verdict["decision"] == "merge" else "")


def ask(text: str, conversation: Conversation, now: datetime.datetime) -> Decision:
    """Ask the contributor for something, once, and close the pull request if
    they don't answer."""
    latest = conversation.asked
    if latest is None or (conversation.replied is not None and conversation.replied > latest):
        if conversation.asks >= MAX_ASKS:
            return Decision("hold", "The conversation has gone on for a while without settling.")
        return Decision("ask", text)
    if now - latest > PATIENCE:
        return Decision("close", "We haven't heard back about this in two weeks, so we're closing it for now. You're "
                                 "welcome to reopen it, or to open a new one, once it's ready.")
    return Decision("none", "waiting for the contributor")
