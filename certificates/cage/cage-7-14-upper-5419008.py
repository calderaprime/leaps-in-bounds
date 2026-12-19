#!/usr/bin/env python3
"""Generate a (7, 14)-graph on 5419008 vertices: the coset graph Cos(G; A, B) for G = SL(2,7) x PSL(2,7) x SL(2,7),
A and B cyclic of order 7.

G = G1 x G2 x G3 with G1 = G3 = SL(2,7) and G2 = PSL(2,7) = SL(2,7)/{+-1} (|G| = 336 * 168 * 336 = 18966528),
A = <(a1,a2,a3)> and B = <(b1,b2,b3)>.  The vertices are the left cosets gA and gB, and each g in G is an edge joining
gA to gB.  A and B meet only in the identity, so the graph is 7-regular and bipartite on 2|G|/7 vertices.
A cycle of length 2s through the edge 1 is an alternating word a1 b1 ... as bs = 1 with every ai in A and bi in B
other than the identity; the girth is at least 14 exactly when the 1 + 2 (6 + 6^2 + ... + 6^6) alternating words of
length at most 6 are distinct elements of G.
G acts by left multiplication, regularly on the edges; the program prints the left multiplications by (a1,a2,a3) and
(b1,b2,b3) as automorphisms (they generate G, so there are two vertex orbits).
Output: sparse6 line, then the two permutations, one per line (format of the cage checker).
"""
import sys

import numpy as np

P = 7
A_MATS = ((0, 6, 1, 2), (2, 6, 1, 0), (1, 1, 0, 1))   # a1, a2, a3 (a2 is taken modulo sign)
B_MATS = ((1, 2, 0, 1), (5, 5, 1, 4), (2, 1, 6, 0))   # b1, b2, b3
CHUNK = 1 << 18
K = 7


def mmul(X, Y):
    a, b, c, d = X
    e, f, g, h = Y
    return ((a * e + b * g) % P, (a * f + b * h) % P, (c * e + d * g) % P, (c * f + d * h) % P)


def mkey(X):
    a, b, c, d = X
    return ((a * P + b) * P + c) * P + d


def main():
    out = sys.stdout.buffer
    # ---- SL(2,7): 336 matrices, ids in order of key
    allm = np.array([(a, b, c, d) for a in range(P) for b in range(P) for c in range(P) for d in range(P)
                     if (a * d - b * c) % P == 1], dtype=np.int64).T
    keys = mkey(tuple(allm))
    order = np.argsort(keys)
    ML = tuple(allm[k][order] for k in range(4))          # 4 arrays of length 336
    keys = keys[order]
    N1 = len(keys)
    assert N1 == 336
    rank = np.full(P ** 4, -1, dtype=np.int64)
    rank[keys] = np.arange(N1)

    def rid(X):
        return rank[mkey(X)]

    ii = np.arange(N1)
    T1 = rid(mmul(tuple(c[:, None] for c in ML), tuple(c[None, :] for c in ML)))      # T1[i, j] = id(m_i m_j)
    assert T1.shape == (N1, N1) and np.all(T1 >= 0)
    neg = rid(tuple((-c) % P for c in ML))                 # id of -m
    cls = np.minimum(ii, neg)                              # canonical id modulo sign
    reps = np.unique(cls)
    N2 = len(reps)
    assert N2 == 168
    cid = np.searchsorted(reps, cls)                       # F1 id -> PSL id
    T2 = cid[T1[reps[:, None], reps[None, :]]]             # T2[c1, c2] = class of rep(c1) rep(c2)

    def mid1(m):
        return int(rank[mkey(m)])

    def mid2(m):
        return int(cid[mid1(m)])

    a1, a2, a3 = mid1(A_MATS[0]), mid2(A_MATS[1]), mid1(A_MATS[2])
    b1, b2, b3 = mid1(B_MATS[0]), mid2(B_MATS[1]), mid1(B_MATS[2])

    e1 = int(rank[mkey((1, 0, 0, 1))])
    e2 = int(cid[e1])

    def powers(g, T, e):
        pw = [e]
        for _ in range(6):
            pw.append(int(T[pw[-1], g]))
        assert int(T[pw[-1], g]) == pw[0] and len(set(pw)) == 7
        return pw

    A1, A2, A3 = powers(a1, T1, e1), powers(a2, T2, e2), powers(a3, T1, e1)
    B1, B2, B3 = powers(b1, T1, e1), powers(b2, T2, e2), powers(b3, T1, e1)
    A2i = np.array([A2[(7 - i) % 7] for i in range(7)], dtype=np.int64)       # a2^-i
    A3i = np.array([A3[(7 - i) % 7] for i in range(7)], dtype=np.int64)
    B2i = np.array([B2[(7 - i) % 7] for i in range(7)], dtype=np.int64)
    B3i = np.array([B3[(7 - i) % 7] for i in range(7)], dtype=np.int64)

    def transversal(pw):
        orb = np.stack([T1[ii, pw[i]] for i in range(7)], axis=1)       # m * g^i
        rep = orb.min(axis=1)
        i_of = np.zeros(N1, dtype=np.int64)
        for i in range(7):
            i_of[T1[rep, pw[i]] == ii] = i
        reps_ = np.unique(rep)
        assert len(reps_) == N1 // 7
        return np.searchsorted(reps_, rep).astype(np.int64), i_of, reps_

    tA, iA, repA = transversal(A1)
    tB, iB, repB = transversal(B1)
    Q1 = N1 // 7
    nA = Q1 * N2 * N1
    n = 2 * nA
    assert n == 5419008

    def a_vertex(g1, g2, g3):
        i = iA[g1]
        return (tA[g1] * N2 + T2[g2, A2i[i]]) * N1 + T1[g3, A3i[i]]

    def b_vertex(g1, g2, g3):
        i = iB[g1]
        return nA + (tB[g1] * N2 + T2[g2, B2i[i]]) * N1 + T1[g3, B3i[i]]

    # ---- sparse6 header
    width = max(1, (n - 1).bit_length())
    head = bytearray(b":~~")
    head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    topbit = 1 << width
    shifts = np.arange(width, -1, -1, dtype=np.int64)
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.int64)
    carry = np.zeros(0, dtype=np.uint8)
    last = 0
    edges = 0
    # B-vertex nA + (t*N2 + g2)*N1 + g3 is the coset (repB[t], g2, g3) B; its neighbours are the A-vertices of (repB[t], g2, g3) b^j
    for v0 in range(0, nA, CHUNK):
        x = np.arange(v0, min(nA, v0 + CHUNK), dtype=np.int64)
        g3 = x % N1
        g2 = (x // N1) % N2
        g1 = repB[x // (N1 * N2)]
        nb = []
        for j in range(7):
            nb.append(a_vertex(T1[g1, B1[j]], T2[g2, B2[j]], T1[g3, B3[j]]))
        nb = np.sort(np.stack(nb, axis=1), axis=1)
        assert np.all(nb[:, 1:] != nb[:, :-1]) and np.all(nb < nA) and np.all(nb >= 0)
        vs = x + nA
        edges += nb.size
        prev = np.concatenate([[last], vs[:-1]])
        jump = vs > prev + 1
        rec = np.full((len(vs), 8), -1, dtype=np.int64)
        rec[jump, 0] = topbit | vs[jump]
        rec[:, 1:] = nb
        rec[~jump, 1] |= topbit
        last = int(vs[-1])
        rec = rec.ravel()
        rec = rec[rec >= 0]
        bits = np.concatenate([carry, ((rec[:, None] >> shifts) & 1).astype(np.uint8).ravel()])
        whole = len(bits) // 6 * 6
        out.write(((bits[:whole].reshape(-1, 6) * weights).sum(axis=1) + 63).astype(np.uint8).tobytes())
        carry = bits[whole:]
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), dtype=np.uint8)])
        out.write(bytes([63 + int((bits * weights).sum())]))
    out.write(b"\n")
    assert edges == 7 * nA == N1 * N2 * N1
    # ---- automorphisms: left multiplication by (a1,a2,a3) and (b1,b2,b3)
    for (x1, x2, x3) in ((a1, a2, a3), (b1, b2, b3)):
        first = True
        for side in (0, 1):
            for v0 in range(0, nA, CHUNK):
                x = np.arange(v0, min(nA, v0 + CHUNK), dtype=np.int64)
                g3 = x % N1
                g2 = (x // N1) % N2
                g1 = (repA if side == 0 else repB)[x // (N1 * N2)]
                h1, h2, h3 = T1[x1, g1], T2[x2, g2], T1[x3, g3]
                img = a_vertex(h1, h2, h3) if side == 0 else b_vertex(h1, h2, h3)
                out.write((b"" if first else b" ") + " ".join(map(str, img.tolist())).encode())
                first = False
        out.write(b"\n")
    out.flush()


if __name__ == "__main__":
    main()
