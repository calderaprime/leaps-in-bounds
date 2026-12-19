#!/usr/bin/env python3
"""Generate a (5, 14)-graph on 137760 vertices: the coset graph Cos(SL(2,41) x Z_5; <(a,1)>, <(b,2)>).

G = SL(2,P) x Z_K, A = <(a,1)>, B = <(b,j)> cyclic of order K (TWIST = j).
The vertices are the left cosets gA and gB, and each g in G is an edge joining
gA to gB, so the graph is K-regular and bipartite on 2|G|/K vertices. Every
coset of A or B has one element with Z_K-part 0, so both sides are copies of
SL(2,P), and h on the A side is joined to h a^z b^(-z/j) on the B side for z
in Z_K (a Haar graph of SL(2,P)). A cycle of length 2s is an alternating word
a1 b1 ... as bs = 1 with letters in A minus 1 and B minus 1. Left
multiplication by SL(2,P) is a group of automorphisms that is regular on each
side; two of them (by a and by b) are printed after the sparse6 line, in the
format of the cage checker.

(With TWIST = 0 the same program builds Cos(SL(2,P); <a>, <b>).)
"""
import sys

import numpy as np

P, K, TWIST = 41, 5, 2
A_GEN = (0, 40, 1, 6)
B_GEN = (23, 3, 6, 24)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a * e + b * g) % P, (a * f + b * h) % P, (c * e + d * g) % P, (c * f + d * h) % P)


def key(m):
    a, b, c, d = m
    return ((a * P + b) * P + c) * P + d


def unkey(k):
    d = k % P
    k = k // P
    c = k % P
    k = k // P
    return (k // P, k % P, c, d)


def powers(g, n):
    out = [(1, 0, 0, 1)]
    for _ in range(n - 1):
        out.append(mul(out[-1], g))
    return out


def sl2_elements():
    inv = np.array([0] + [pow(x, P - 2, P) for x in range(1, P)], dtype=np.int64)
    a = np.repeat(np.arange(1, P, dtype=np.int64), P * P)
    b = np.tile(np.repeat(np.arange(P, dtype=np.int64), P), P - 1)
    c = np.tile(np.arange(P, dtype=np.int64), (P - 1) * P)
    d = (1 + b * c) % P * inv[a] % P
    b0 = np.repeat(np.arange(1, P, dtype=np.int64), P)
    d0 = np.tile(np.arange(P, dtype=np.int64), P - 1)
    c0 = (P - inv[b0]) % P
    z = np.zeros_like(b0)
    return (np.concatenate([z, a]), np.concatenate([b0, b]), np.concatenate([c0, c]), np.concatenate([d0, d]))


def encode_sparse6_edges(n, hi, lo):
    """sparse6 of a simple graph from edge arrays with lo < hi, sorted by (hi, lo)."""
    width = max(1, (n - 1).bit_length())
    out = bytearray(b":")
    if n < 63:
        out.append(63 + n)
    elif n < 258048:
        out.append(126)
        out.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        out.extend((126, 126))
        out.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    buf = size = last = 0
    top = 1 << width
    for v, u in zip(hi.tolist(), lo.tolist()):
        if v > last + 1:
            buf = (buf << (width + 1)) | top | v
            size += width + 1
            last = v
        buf = (buf << (width + 1)) | ((top if v > last else 0) | u)
        size += width + 1
        last = v
        while size >= 6:
            size -= 6
            out.append(63 + (buf >> size))
            buf &= (1 << size) - 1
    if size:
        pad = 6 - size
        out.append(63 + (buf << pad) + (1 << pad) - 1)
    out.append(10)
    return bytes(out)


def main():
    out = sys.stdout.buffer
    g = sl2_elements()
    apow, bpow = powers(A_GEN, K), powers(B_GEN, K)
    assert mul(apow[-1], A_GEN) == (1, 0, 0, 1) and mul(bpow[-1], B_GEN) == (1, 0, 0, 1)
    if TWIST == 0:
        def coset_key(x, pw):
            return np.min(np.stack([key(mul(x, s)) for s in pw]), axis=0)

        ua, ia = np.unique(coset_key(g, apow), return_inverse=True)
        ub, ib = np.unique(coset_key(g, bpow), return_inverse=True)
        na = len(ua)
        n = na + len(ub)
        lo, hi = ia.astype(np.int64), na + ib.astype(np.int64)

        def image(h):
            return np.concatenate([
                np.searchsorted(ua, coset_key(mul(h, unkey(ua)), apow)),
                na + np.searchsorted(ub, coset_key(mul(h, unkey(ub)), bpow)),
            ])
    else:
        keys = np.sort(key(g))
        na = len(keys)
        n = 2 * na
        h = unkey(keys)
        m = pow(TWIST, -1, K)
        lo = np.tile(np.arange(na, dtype=np.int64), K)
        hi = np.concatenate([
            na + np.searchsorted(keys, key(mul(h, mul(apow[z], bpow[(-z * m) % K])))) for z in range(K)
        ])

        def image(x):
            i = np.searchsorted(keys, key(mul(x, h)))
            return np.concatenate([i, na + i])
    order = np.lexsort((lo, hi))
    lo, hi = lo[order], hi[order]
    assert np.all(np.diff(hi * n + lo) > 0)
    out.write(encode_sparse6_edges(n, hi, lo))
    for x in (A_GEN, B_GEN):
        out.write((" ".join(map(str, image(x).tolist())) + "\n").encode())


if __name__ == "__main__":
    main()
