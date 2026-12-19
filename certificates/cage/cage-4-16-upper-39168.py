#!/usr/bin/env python3
"""Cos(G; A, B) for G = PSL(2,17) x M, M = C8 : C4 (SmallGroup(32,13)) given as a permutation group on 12 points,
A = <(a, a')>, B = <(b, b')> cyclic of order 4.  Vertices: left cosets gA and gB; each g in G is an edge joining gA to gB.
4-regular, bipartite, on 2|G|/4 = 39168 vertices.  G acts by left multiplication; the output is the sparse6 line followed by the
left multiplications by (a, a') and (b, b') as vertex permutations (they generate G, so there are two vertex orbits)."""
import sys

import numpy as np

P = 17
A_H = (0, 16, 1, 6)     # a in SL(2,17), order 4 modulo +-1
B_H = (5, 9, 8, 1)      # b in SL(2,17), order 4 modulo +-1
GENS_M = [  # generators of M on points 1..12 (cycle notation)
    [(1, 2, 3, 4), (6, 9), (7, 11), (10, 12)],
    [(5, 6, 7, 9, 8, 10, 11, 12)],
    [(5, 7, 8, 11), (6, 9, 10, 12)],
    [(1, 3), (2, 4)],
    [(5, 8), (6, 10), (7, 11), (9, 12)],
]
A_M = [(1, 2, 3, 4), (6, 9), (7, 11), (10, 12)]                 # a'
B_M = [(1, 2, 3, 4), (5, 6, 8, 10), (7, 12, 11, 9)]             # b'
K = 4


def cyc(cycles, n=12):
    p = list(range(1, n + 1))
    for c in cycles:
        for i in range(len(c)):
            p[c[i] - 1] = c[(i + 1) % len(c)]
    return tuple(p)


def pmul(x, y):   # apply x first, then y
    return tuple(y[i - 1] for i in x)


def canon(m):
    for x in m:
        if x:
            return m if x <= (P - 1) // 2 else tuple((P - y) % P for y in m)


def mmul(X, Y):
    return canon(((X[0] * Y[0] + X[1] * Y[2]) % P, (X[0] * Y[1] + X[1] * Y[3]) % P,
                  (X[2] * Y[0] + X[3] * Y[2]) % P, (X[2] * Y[1] + X[3] * Y[3]) % P))


def encode_sparse6_edges(n, hi, lo):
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
    # ---- PSL(2,17): matrices modulo +-1 in normal form
    hs = set()
    for a in range(P):
        for b in range(P):
            for c in range(P):
                for d in range(P):
                    if (a * d - b * c) % P == 1:
                        hs.add(canon((a, b, c, d)))
    H = sorted(hs)
    assert len(H) == P * (P * P - 1) // 2
    hidx = {h: i for i, h in enumerate(H)}
    # ---- M: closure of the generators
    gm = [cyc(c) for c in GENS_M]
    idm = tuple(range(1, 13))
    Ml = [idm]
    seen = {idm}
    for x in Ml:
        for g in gm:
            y = pmul(x, g)
            if y not in seen:
                seen.add(y)
                Ml.append(y)
    assert len(Ml) == 32
    midx = {m: i for i, m in enumerate(Ml)}
    nm = len(Ml)
    ap, bp = cyc(A_M), cyc(B_M)
    a_id, b_id = midx[ap], midx[bp]
    # ---- right and left multiplication tables of the two generators
    a_h, b_h = canon(A_H), canon(B_H)
    RA_h = np.array([hidx[mmul(h, a_h)] for h in H]); RB_h = np.array([hidx[mmul(h, b_h)] for h in H])
    LA_h = np.array([hidx[mmul(a_h, h)] for h in H]); LB_h = np.array([hidx[mmul(b_h, h)] for h in H])
    RA_m = np.array([midx[pmul(m, ap)] for m in Ml]); RB_m = np.array([midx[pmul(m, bp)] for m in Ml])
    LA_m = np.array([midx[pmul(ap, m)] for m in Ml]); LB_m = np.array([midx[pmul(bp, m)] for m in Ml])
    nh = len(H)
    N = nh * nm
    g = np.arange(N, dtype=np.int64)
    gh, gmm = g // nm, g % nm
    RA = RA_h[gh] * nm + RA_m[gmm]; RB = RB_h[gh] * nm + RB_m[gmm]
    LA = LA_h[gh] * nm + LA_m[gmm]; LB = LB_h[gh] * nm + LB_m[gmm]

    def cosets(R):
        orb = [g]
        for _ in range(K - 1):
            orb.append(R[orb[-1]])
        assert np.all(R[orb[-1]] == g)
        orb = np.stack(orb, axis=1)
        assert np.all(np.sort(orb, axis=1)[:, 1:] != np.sort(orb, axis=1)[:, :-1])   # order exactly K, free action
        rep = orb.min(axis=1)
        reps = np.unique(rep)
        return np.searchsorted(reps, rep), reps

    idA, repA = cosets(RA)
    idB, repB = cosets(RB)
    nA = len(repA)
    assert nA == len(repB) == N // K
    n = 2 * nA
    lo = idA; hi = nA + idB
    order = np.lexsort((lo, hi))
    lo, hi = lo[order], hi[order]
    assert np.all(np.diff(hi * n + lo) > 0), "multiple edge"
    out = sys.stdout.buffer
    out.write(encode_sparse6_edges(n, hi, lo))
    for LX in (LA, LB):
        img = np.concatenate([idA[LX[repA]], nA + idB[LX[repB]]])
        assert len(np.unique(img)) == n
        out.write(" ".join(map(str, img.tolist())).encode() + b"\n")
    out.flush()


if __name__ == "__main__":
    main()
