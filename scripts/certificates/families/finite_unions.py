"""Finite unions numbers FU_m(k)."""

import re
from math import prod
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..witness import BASE36, read_symbols


def finite_unions_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.FiniteUnions.{name}", [params["m"], params["k"], value]


def finite_unions_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """FU_2(k) >= value is witnessed by a k-coloring of the nonempty subsets of
    a set of n = value - 1 elements with no two disjoint nonempty subsets X and
    Y such that X, Y and X ∪ Y have the same color.

    The set is split into blocks of the given sizes s_1, ..., s_r, and the
    color of a subset depends only on how many elements it has in each block:
    a vector (a_1, ..., a_r) with 0 <= a_i <= s_i. Disjoint subsets with
    vectors a and b exist exactly when a + b <= s, and their union has vector
    a + b, so the coloring is valid exactly when no nonzero a and b with
    a + b <= s have c(a) = c(b) = c(a + b).
    """
    if bound != "lower":
        raise CertificateError("Finite unions witnesses can only certify lower bounds")
    if params["m"] != 2:
        raise CertificateError("Finite unions witnesses are only checked for m = 2 so far")
    witness = cert["witness"]
    if witness.get("format") != "block-coloring":
        raise CertificateError("Finite unions witnesses must use format: block-coloring")
    k = params["k"]
    if not 1 <= k <= len(BASE36):
        raise CertificateError(f"Colorings can have at most {len(BASE36)} colors")
    blocks = witness.get("blocks")
    if not isinstance(blocks, list) or not all(isinstance(s, int) and not isinstance(s, bool) and s > 0 for s in blocks):
        raise CertificateError("blocks must be a list of positive integers, the sizes of the blocks")
    if sum(blocks) != value - 1:
        raise CertificateError(f"The blocks have {sum(blocks)} elements in all, but a lower bound of {value} needs {value - 1}")
    colors = read_symbols(cert, BASE36[:k], "Coloring")
    shape = tuple(s + 1 for s in blocks)
    if len(colors) != prod(shape) - 1:
        raise CertificateError(f"Coloring has {len(colors)} colors, but blocks of sizes {blocks} need {prod(shape) - 1}")
    # Colors of the vectors in lexicographic order, with the zero vector
    # (the empty set) given a color that matches no other
    c = np.empty(prod(shape), dtype=np.int8)
    c[0] = -1
    c[1:] = np.frombuffer(colors.encode(), dtype=np.uint8)
    c[1:] = np.where(c[1:] >= ord("a"), c[1:] - ord("a") + 10, c[1:] - ord("0"))
    c = c.reshape(shape)
    for a in np.ndindex(shape):
        if not any(a):
            continue
        # b ranges over vectors with a + b <= s; the zero vector never matches
        b = tuple(slice(0, s - x + 1) for s, x in zip(blocks, a))
        a_plus_b = tuple(slice(x, None) for x in a)
        clash = (c[b] == c[a]) & (c[a_plus_b] == c[a])
        if clash.any():
            found = tuple(int(x) for x in np.argwhere(clash)[0])
            union = tuple(x + y for x, y in zip(a, found))
            raise CertificateError(
                f"Subsets with block counts {list(a)} and {list(found)} and their union, with {list(union)}, all have color {BASE36[c[a]]}"
            )


FAMILIES = {
    "finite-unions": Family(
        id_pattern=re.compile(r"finite-unions-(?P<m>\d+)-(?P<k>\d+)"),
        lean_module="LeapsInBounds.Statements.FiniteUnions",
        lean_statement=finite_unions_lean_statement,
        check_witness=finite_unions_check_witness,
        witness_bound="lower",
    ),
}
