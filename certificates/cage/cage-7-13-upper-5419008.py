#!/usr/bin/env python3
"""Generate a (7, 13)-graph on 5419008 vertices: an SL(2,7)-equivariant edge switch of a (7, 14)-graph.

Start: the (7, 14) coset graph X = Cos(G; A, B), G = SL(2,7) x PSL(2,7) x SL(2,7) (order 18966528), A = <(a1,a2,a3)>,
B = <(b1,b2,b3)> cyclic of order 7 (certificate cage-7-14-upper-5419008).  Vertices: the cosets gA and gB; each g in G
is an edge joining gA to gB.  X is 7-regular, bipartite, of girth 14, with 5419008 vertices.

Switch.  Let H = SL(2,7) x 1 x 1 (order 336), acting on X by left multiplication; H acts freely on the vertices.
Put u1 = A, v1 = B (the edge g = 1) and u2 = gA, v2 = gB (the edge g) with g = (w, 1, -I), w = [[0,1],[6,0]].
In X, d(u1,u2) = d(v1,v2) = 12.  For every h in H delete the edges h u1 - h v1 and h u2 - h v2 and add the edges
h u1 - h u2 and h v1 - h v2.  The four H-orbits are pairwise disjoint, so the result X' is 7-regular and simple, H acts
on it, and every cycle of length <= 12 of X' passes through a new edge.  X' has girth exactly 13.

Output (format of the cage checker): the sparse6 line of X', then two lines, the permutations of the vertices induced
by left multiplication by (s,1,1) and (t,1,1), s = [[1,1],[0,1]], t = [[0,6],[1,0]], which generate H (X' has 16128
orbits of H).  Numpy only.
"""
import sys

import numpy as np

P = 7
A_MATS = ((0, 6, 1, 2), (2, 6, 1, 0), (1, 1, 0, 1))   # a1, a2, a3 (a2 is taken modulo sign)
B_MATS = ((1, 2, 0, 1), (5, 5, 1, 4), (2, 1, 6, 0))   # b1, b2, b3
SW_G = ((0, 1, 6, 0), (1, 0, 0, 1), (6, 0, 0, 6))     # the switching edge g = (w, 1, -I)
H_GENS = ((1, 1, 0, 1), (0, 6, 1, 0))                 # s, t: generators of SL(2,7)
CHUNK = 1 << 18
EXPECT = (2126593, 7343, 3055290, 2716847)            # ids of u1, u2, v1, v2 (sanity check)


def mmul(X, Y):
    a, b, c, d = X
    e, f, g, h = Y
    return ((a * e + b * g) % P, (a * f + b * h) % P, (c * e + d * g) % P, (c * f + d * h) % P)


def mkey(X):
    a, b, c, d = X
    return ((a * P + b) * P + c) * P + d


def write_switched(out, nA, b_neighbors, U1, U2, V1, V2):
    """Write the sparse6 line of X' = X with, for every i, the edges U1[i]-V1[i] and U2[i]-V2[i] deleted and the edges
    U1[i]-U2[i] and V1[i]-V2[i] added.  X is bipartite on the A-vertices 0..nA-1 and the B-vertices nA..2nA-1;
    b_neighbors(x) gives the 7 A-neighbours of the B-vertex nA + x (x an array of indices)."""
    n = 2 * nA
    N1 = len(U1)
    allv = np.concatenate([U1, U2, V1, V2])
    assert len(np.unique(allv)) == 4 * N1 and np.all(U1 < nA) and np.all(U2 < nA) and np.all(V1 >= nA) and np.all(V2 >= nA)
    for X, Y in ((U1, V1), (U2, V2)):                      # the deleted edges exist
        assert np.all((b_neighbors(Y - nA) == X[:, None]).sum(axis=1) == 1)
    del_nb = np.full(nA, -1, dtype=np.int64)              # B vertex nA + x -> deleted A-neighbour
    del_nb[V1 - nA] = U1
    del_nb[V2 - nA] = U2
    small = np.full(nA, -1, dtype=np.int64)               # B vertex nA + x -> new B-neighbour with smaller id
    lo, hi = np.minimum(V1, V2), np.maximum(V1, V2)
    small[hi - nA] = lo
    alo, ahi = np.minimum(U1, U2), np.maximum(U1, U2)     # new A-A edges (alo, ahi): recorded under ahi
    o = np.argsort(ahi)
    ahi, alo = ahi[o], alo[o]
    assert len(np.unique(ahi)) == N1

    # ---- sparse6 header
    width = max(1, (n - 1).bit_length())
    if n <= 62:
        head = bytearray(b":" + bytes([63 + n]))
    elif n <= 258047:
        head = bytearray(b":~" + bytes(63 + ((n >> s) & 63) for s in (12, 6, 0)))
    else:
        head = bytearray(b":~~" + bytes(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0)))
    out.write(bytes(head))
    topbit = 1 << width
    shifts = np.arange(width, -1, -1, dtype=np.int64)
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.int64)
    state = {"carry": np.zeros(0, dtype=np.uint8), "last": 0, "edges": 0}

    def emit(vs, nb):
        """vs: ascending vertex ids; nb: (m, c) array of neighbours smaller than vs, -1 = unused (valid ones first)."""
        state["edges"] += int((nb >= 0).sum())
        prev = np.concatenate([[state["last"]], vs[:-1]])
        jump = vs > prev + 1
        rec = np.full((len(vs), nb.shape[1] + 1), -1, dtype=np.int64)
        rec[jump, 0] = topbit | vs[jump]
        rec[:, 1:] = nb
        rec[~jump, 1] |= topbit
        state["last"] = int(vs[-1])
        rec = rec.ravel()
        rec = rec[rec >= 0]
        bits = np.concatenate([state["carry"], ((rec[:, None] >> shifts) & 1).astype(np.uint8).ravel()])
        whole = len(bits) // 6 * 6
        out.write(((bits[:whole].reshape(-1, 6) * weights).sum(axis=1) + 63).astype(np.uint8).tobytes())
        state["carry"] = bits[whole:]

    emit(ahi, alo[:, None])                                # the 336 new A-A edges
    BIG = 1 << 40
    for v0 in range(0, nA, CHUNK):
        x = np.arange(v0, min(nA, v0 + CHUNK), dtype=np.int64)
        nb = b_neighbors(x)
        nb[nb == del_nb[x][:, None]] = -1
        nb = np.concatenate([nb, small[x][:, None]], axis=1)
        nb = np.where(nb < 0, BIG, nb)
        nb.sort(axis=1)
        nb = np.where(nb == BIG, -1, nb)
        emit(x + nA, nb)
    if len(state["carry"]):
        bits = np.concatenate([state["carry"], np.ones(6 - len(state["carry"]), dtype=np.uint8)])
        out.write(bytes([63 + int((bits * weights).sum())]))
    out.write(b"\n")
    assert state["edges"] == b_neighbors(np.arange(1)).shape[1] * nA, state["edges"]


def main():
    out = sys.stdout.buffer
    allm = np.array([(a, b, c, d) for a in range(P) for b in range(P) for c in range(P) for d in range(P)
                     if (a * d - b * c) % P == 1], dtype=np.int64).T
    keys = mkey(tuple(allm))
    order = np.argsort(keys)
    ML = tuple(allm[k][order] for k in range(4))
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
    neg = rid(tuple((-c) % P for c in ML))
    cls = np.minimum(ii, neg)
    reps = np.unique(cls)
    N2 = len(reps)
    assert N2 == 168
    cid = np.searchsorted(reps, cls)                       # SL id -> PSL id
    T2 = cid[T1[reps[:, None], reps[None, :]]]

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
    A2i = np.array([A2[(7 - i) % 7] for i in range(7)], dtype=np.int64)
    A3i = np.array([A3[(7 - i) % 7] for i in range(7)], dtype=np.int64)
    B2i = np.array([B2[(7 - i) % 7] for i in range(7)], dtype=np.int64)
    B3i = np.array([B3[(7 - i) % 7] for i in range(7)], dtype=np.int64)

    def transversal(pw):
        orb = np.stack([T1[ii, pw[i]] for i in range(7)], axis=1)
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

    def a_vertex(g1, g2, g3):          # vertex (g1,g2,g3) A
        i = iA[g1]
        return (tA[g1] * N2 + T2[g2, A2i[i]]) * N1 + T1[g3, A3i[i]]

    def b_vertex(g1, g2, g3):          # vertex (g1,g2,g3) B
        i = iB[g1]
        return nA + (tB[g1] * N2 + T2[g2, B2i[i]]) * N1 + T1[g3, B3i[i]]

    def b_neighbors(x):                # x: B-vertex indices 0..nA-1 (id nA + x); the 7 A-neighbours
        g3 = x % N1
        g2 = (x // N1) % N2
        g1 = repB[x // (N1 * N2)]
        return np.stack([a_vertex(T1[g1, B1[j]], T2[g2, B2[j]], T1[g3, B3[j]]) for j in range(7)], axis=1)

    # ---- the switch: all H-translates (H = the first factor SL(2,7), ids 0..335) of u1, v1, u2, v2
    gg1, gg2, gg3 = mid1(SW_G[0]), mid2(SW_G[1]), mid1(SW_G[2])
    hs = np.arange(N1, dtype=np.int64)
    U1 = a_vertex(hs, np.full(N1, e2), np.full(N1, e1))
    V1 = b_vertex(hs, np.full(N1, e2), np.full(N1, e1))
    U2 = a_vertex(T1[hs, gg1], np.full(N1, gg2), np.full(N1, gg3))
    V2 = b_vertex(T1[hs, gg1], np.full(N1, gg2), np.full(N1, gg3))
    assert (int(U1[e1]), int(U2[e1]), int(V1[e1]), int(V2[e1])) == EXPECT
    allv = np.concatenate([U1, U2, V1, V2])
    assert len(np.unique(allv)) == 4 * N1 and np.all(U1 < nA) and np.all(U2 < nA) and np.all(V1 >= nA) and np.all(V2 >= nA)
    for X, Y in ((U1, V1), (U2, V2)):                      # the deleted edges exist
        assert np.all((b_neighbors(Y - nA) == X[:, None]).sum(axis=1) == 1)
    write_switched(out, nA, b_neighbors, U1, U2, V1, V2)
    # ---- automorphisms: left multiplication by (s,1,1) and (t,1,1)
    for m in H_GENS:
        x1 = mid1(m)
        first = True
        for side in (0, 1):
            for v0 in range(0, nA, CHUNK):
                x = np.arange(v0, min(nA, v0 + CHUNK), dtype=np.int64)
                g3 = x % N1
                g2 = (x // N1) % N2
                g1 = (repA if side == 0 else repB)[x // (N1 * N2)]
                h1 = T1[x1, g1]
                img = a_vertex(h1, g2, g3) if side == 0 else b_vertex(h1, g2, g3)
                out.write((b"" if first else b" ") + " ".join(map(str, img.tolist())).encode())
                first = False
        out.write(b"\n")
    out.flush()




if __name__ == "__main__":
    main()
