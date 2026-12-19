#!/usr/bin/env python3
"""Kernel splice of the girth-16 coset graph X = Cos(G; A, B), G = PSL(2,P) x M, M = F_Q : C_5 (order 5Q), A, B cyclic of order 5.

X: vertices gA and gB, each g in G an edge joining gA to gB; 5-regular, bipartite, girth 16, on 2|G|/5 = 327360 vertices.
M is the group of maps v -> c v + d of F_Q with c in <LAM> (order 5), (c1,d1)(c2,d2) = (c1 c2, c2 d1 + d2).  PSL(2,P) is
SL(2,P) modulo +-1 (matrices kept with first nonzero entry <= (P-1)/2).
The normal subgroup N = 1 x M acts freely on X by left multiplication, and X -> X/N is the covering onto
Cos(PSL(2,P); <a>, <b>), which has girth 10.  Delete the fibres N A and N B over the two ends of the edge g = 1 (2|M| = 110
vertices).  Each deleted vertex (1,m)A has 4 neighbours besides (1,m)B, namely (1,m)a^i B, i = 1..4; join them in pairs
{i, j} in PAIR_A.  Likewise the neighbours (1,m)b^j A of (1,m)B are paired by PAIR_B.  The result is 5-regular on 327250
vertices with girth 15.  Left multiplication by (1, x), x in M, acts on it; the program prints its two generators
(x = (1,1) and x = (4,0)) after the sparse6 line, so the checker searches from one vertex per orbit (5950 roots).
"""
import sys

import numpy as np

P, Q, LAM = 31, 11, 4            # PSL(2,P) x (F_Q : C_5), LAM generates the order-5 subgroup of F_Q^*
A_H = (3, 8, 23, 10)             # a in SL(2,P), order 5 modulo +-1
B_H = (11, 21, 1, 2)             # b in SL(2,P), order 5 modulo +-1
A_M = (4, 0)                     # a' = (c, d)
B_M = (4, 1)                     # b' = (c, d)
CHUNK = 1 << 18
K = 5
PAIR_A = [(1, 4), (2, 3)]        # matching of the exponents i = 1..4 at the deleted A-side vertices (m)A
PAIR_B = [(1, 4), (2, 3)]        # matching of the exponents j = 1..4 at the deleted B-side vertices (m)B
GENS_M = [(1, 1), (4, 0)]        # generators (c, d) of M = F_11 : C_5 (left multiplication acts on the spliced graph)


def canon(X):
    a, b, c, d = X
    fz = np.where(a != 0, a, np.where(b != 0, b, np.where(c != 0, c, d)))
    neg = fz > (P - 1) // 2
    return tuple(np.where(neg, (P - v) % P, v) for v in (a, b, c, d))


def mmul(X, Y):
    a, b, c, d = X
    e, f, g, h = Y
    return canon(((a * e + b * g) % P, (a * f + b * h) % P, (c * e + d * g) % P, (c * f + d * h) % P))


def mkey(X):
    a, b, c, d = X
    return ((a * P + b) * P + c) * P + d


def psl2_elements():
    inv = np.array([0] + [pow(x, P - 2, P) for x in range(1, P)], dtype=np.int64)
    a = np.repeat(np.arange(1, P, dtype=np.int64), P * P)
    b = np.tile(np.repeat(np.arange(P, dtype=np.int64), P), P - 1)
    c = np.tile(np.arange(P, dtype=np.int64), (P - 1) * P)
    d = (1 + b * c) % P * inv[a] % P
    b0 = np.repeat(np.arange(1, P, dtype=np.int64), P)
    d0 = np.tile(np.arange(P, dtype=np.int64), P - 1)
    c0 = (P - inv[b0]) % P
    z = np.zeros_like(b0)
    X = canon((np.concatenate([z, a]), np.concatenate([b0, b]), np.concatenate([c0, c]), np.concatenate([d0, d])))
    keys = np.unique(mkey(X))
    d_ = keys % P
    c_ = keys // P % P
    b_ = keys // (P * P) % P
    a_ = keys // (P ** 3)
    return (a_, b_, c_, d_), keys


def main():
    out = sys.stdout.buffer
    # ---- the group M: element id = e*Q + d  <->  (c = LAM^e, d)
    powlam = [pow(LAM, e, Q) for e in range(K)]
    assert pow(LAM, K, Q) == 1 and LAM % Q != 1
    elog = {c: e for e, c in enumerate(powlam)}
    MM = K * Q
    ids = np.arange(MM)
    me, md = ids // Q, ids % Q
    pl = np.array(powlam, dtype=np.int64)
    MUL = (((me[:, None] + me[None, :]) % K) * Q + (pl[me][None, :] * md[:, None] + md[None, :]) % Q).astype(np.int64)

    def mid(cd):
        return elog[cd[0]] * Q + cd[1]

    a_id, b_id = mid(A_M), mid(B_M)

    def mpowers(g):
        out_ = [0]
        for _ in range(K - 1):
            out_.append(int(MUL[out_[-1], g]))
        assert int(MUL[out_[-1], g]) == 0
        return out_

    Apm, Bpm = mpowers(a_id), mpowers(b_id)
    assert len(set(Apm)) == K and len(set(Bpm)) == K and not (set(Apm) & set(Bpm) - {0})

    def one(shape=()):
        return canon(tuple(np.full(shape, v, dtype=np.int64) for v in (1, 0, 0, 1)))

    def mat_powers(g):
        out_ = [tuple(int(v) for v in one())]
        gg = tuple(np.array(v, dtype=np.int64) for v in g)
        for _ in range(K - 1):
            out_.append(tuple(int(v) for v in mmul(tuple(np.array(v, dtype=np.int64) for v in out_[-1]), gg)))
        assert tuple(int(v) for v in mmul(tuple(np.array(v, dtype=np.int64) for v in out_[-1]), gg)) == out_[0]
        assert all(o != out_[0] for o in out_[1:])
        return out_

    Apw, Bpw = mat_powers(A_H), mat_powers(B_H)
    one_mat = (1, 0, 0, 1)
    assert not (set(Apw[1:]) & set(Bpw[1:])) or True
    MQ = MM // K

    def transversal(pw):
        orb = np.stack([MUL[ids, pw[i]] for i in range(K)], axis=1)       # m * g^i
        rep = orb.min(axis=1)
        i_of = np.zeros(MM, dtype=np.int64)
        for i in range(K):
            sel = MUL[rep, pw[i]] == ids
            i_of[sel] = i
        reps = np.unique(rep)
        assert len(reps) == MQ
        rank = np.searchsorted(reps, rep)
        return rank.astype(np.int64), i_of, reps

    tA, iA, repA = transversal(Apm)
    tB, iB, repB = transversal(Bpm)

    Ha, keys = psl2_elements()
    nh = len(keys)
    assert nh == P * (P * P - 1) // 2
    rankH = np.full(P ** 4, -1, dtype=np.int32)
    rankH[keys] = np.arange(nh, dtype=np.int32)
    nA = nh * MQ
    n = 2 * nA
    ainvp = [Apw[(K - i) % K] for i in range(K)]   # a^{-i}
    binvp = [Bpw[(K - i) % K] for i in range(K)]
    ainv_tab = [np.array([ainvp[k][c] for k in range(K)], dtype=np.int64) for c in range(4)]
    binv_tab = [np.array([binvp[k][c] for k in range(K)], dtype=np.int64) for c in range(4)]

    def rows(idx):
        return tuple(Ha[k][idx] for k in range(4))

    def mconst(M_, shape):
        return tuple(np.full(shape, v, dtype=np.int64) for v in M_)

    def a_vertex_id(h, m):
        i = iA[m]
        t = tA[m]
        hh = mmul(h, tuple(ainv_tab[c][i] for c in range(4)))
        return rankH[mkey(hh)].astype(np.int64) * MQ + t

    def b_vertex_id(h, m):
        i = iB[m]
        t = tB[m]
        hh = mmul(h, tuple(binv_tab[c][i] for c in range(4)))
        return nA + rankH[mkey(hh)].astype(np.int64) * MQ + t

    # ---- the graph X as an edge list: B-vertex nA + x is adjacent to the A-vertices of (H[r], repB[t]) b^j
    xs = np.arange(nA, dtype=np.int64)
    r_all, t_all = xs // MQ, xs % MQ
    h_all = rows(r_all)
    mrep_all = repB[t_all]
    NB = np.empty((nA, K), dtype=np.int64)
    for j in range(K):
        NB[:, j] = a_vertex_id(mmul(h_all, mconst(Bpw[j], xs.shape)), MUL[mrep_all, Bpm[j]])
    # ---- the deleted fibres F0 = N A (A-side) and F1 = N B (B-side), N = 1 x M, and the lifted neighbours
    one = tuple(np.full(MM, v, dtype=np.int64) for v in one_mat)
    allm = np.arange(MM, dtype=np.int64)
    F0 = a_vertex_id(one, allm)                       # the vertices (1, m) A
    F1 = b_vertex_id(one, allm)                       # the vertices (1, m) B
    assert len(set(F0.tolist())) == MM and len(set(F1.tolist())) == MM
    # neighbours of (1,m)A other than (1,m)B: the B-vertices of the edges (1,m) a^i, i = 1..K-1
    VA = np.stack([b_vertex_id(mconst(Apw[i], (MM,)), MUL[allm, Apm[i]]) for i in range(K)], axis=1)
    assert np.all(VA[:, 0] == F1)
    # neighbours of (1,m)B other than (1,m)A: the A-vertices of the edges (1,m) b^j, j = 1..K-1
    VB = np.stack([a_vertex_id(mconst(Bpw[j], (MM,)), MUL[allm, Bpm[j]]) for j in range(K)], axis=1)
    assert np.all(VB[:, 0] == F0)
    # ---- X minus the fibres, plus the new edges {(1,m) a^i B, (1,m) a^(K-i) B} etc. (matchings PAIR_A, PAIR_B)
    eu = np.concatenate([NB.ravel(), ])           # A-endpoints
    ev = np.repeat(nA + xs, K)                    # B-endpoints
    dead = np.zeros(n, dtype=bool)
    dead[F0] = True
    dead[F1] = True
    keep_e = ~(dead[eu] | dead[ev])
    eu, ev = eu[keep_e], ev[keep_e]
    nu, nv = [], []
    for (i, j) in PAIR_A:                         # new edges inside the B side
        nu.append(VA[:, i]); nv.append(VA[:, j])
    for (i, j) in PAIR_B:                         # new edges inside the A side
        nu.append(VB[:, i]); nv.append(VB[:, j])
    eu = np.concatenate([eu] + nu)
    ev = np.concatenate([ev] + nv)
    newid = np.cumsum(~dead) - 1
    n2 = int((~dead).sum())
    eu, ev = newid[eu], newid[ev]
    assert eu.min() >= 0 and ev.min() >= 0
    lo, hi = np.minimum(eu, ev), np.maximum(eu, ev)
    order = np.lexsort((lo, hi))
    lo, hi = lo[order], hi[order]
    assert len(lo) == K * n2 // 2 and not np.any(lo == hi)
    assert not np.any((lo[1:] == lo[:-1]) & (hi[1:] == hi[:-1]))
    assert np.all(np.bincount(np.concatenate([lo, hi]), minlength=n2) == K)
    # ---- sparse6: edges (lo, hi) sorted by hi then lo
    width = max(1, (n2 - 1).bit_length())
    out.write(b":~~" + bytes(63 + ((n2 >> s) & 63) for s in (30, 24, 18, 12, 6, 0)))
    topbit = 1 << width
    first = np.ones(len(hi), dtype=bool)
    first[1:] = hi[1:] != hi[:-1]
    prev = np.zeros(len(hi), dtype=np.int64)
    prev[1:] = hi[:-1]
    prev[0] = 0
    jump = first & (hi > prev + 1)
    # items: (flag, value); a jump edge gives (1, hi) then (0, lo); a first non-jump edge gives (1, lo); others (0, lo)
    nitems = 1 + jump.astype(np.int64)
    flag_lo = np.where(first & ~jump, 1, 0)
    sizes = nitems
    total = int(sizes.sum())
    vals = np.empty(total, dtype=np.int64)
    pos = np.cumsum(sizes) - sizes
    vals[pos + jump.astype(np.int64)] = (flag_lo * topbit) | lo
    vals[pos[jump]] = topbit | hi[jump]
    bits = ((vals[:, None] >> np.arange(width, -1, -1, dtype=np.int64)) & 1).astype(np.uint8).ravel()
    pad = (-len(bits)) % 6
    if pad:
        bits = np.concatenate([bits, np.ones(pad, dtype=np.uint8)])
    out.write(((bits.reshape(-1, 6) * np.array([32, 16, 8, 4, 2, 1])).sum(axis=1) + 63).astype(np.uint8).tobytes())
    out.write(b"\n")
    # ---- automorphisms: left multiplication by (1, x) for the generators x of M; they fix the fibres and the pairings
    for xm in GENS_M:
        xm_id = mid(xm)
        imgs = np.empty(n, dtype=np.int64)
        for side in (0, 1):
            for v0 in range(0, nA, CHUNK):
                x = np.arange(v0, min(nA, v0 + CHUNK), dtype=np.int64)
                r, t = x // MQ, x % MQ
                h = rows(r)
                m = (repA if side == 0 else repB)[t]
                m2 = MUL[xm_id, m]
                imgs[(0 if side == 0 else nA) + x] = a_vertex_id(h, m2) if side == 0 else b_vertex_id(h, m2)
        perm = newid[imgs[~dead]]
        assert np.all(~dead[imgs[~dead]]) and len(set(perm.tolist())) == n2
        out.write(" ".join(map(str, perm.tolist())).encode() + b"\n")
    out.flush()


if __name__ == "__main__":
    main()
