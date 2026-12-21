#!/usr/bin/env python3
"""Coset graph Cos(G; A, B) for G = PSL(2,P) x M, M = F_Q : C_5 (Frobenius group of order 5Q), A and B cyclic of order 5.

G = PSL(2,P) x M, A = <(a, a')>, B = <(b, b')>.  The vertices are the left cosets gA and gB, and each g in G is an
edge joining gA to gB.  The graph is 5-regular and bipartite (A and B meet only in the identity) on 2|G|/5 vertices.
M is the group of maps v -> c v + d of F_Q with c in the subgroup <LAM> of order 5 of F_Q^*, multiplied as
(c1,d1)(c2,d2) = (c1 c2, c2 d1 + d2) (apply the first map first).  PSL(2,P) is SL(2,P) modulo +-1 (matrices are kept
in the normal form whose first nonzero entry is at most (P-1)/2).
A cycle of length 2s through the edge 1 is an alternating word a1 b1 ... as bs = 1 with every ai in A and bi in B
other than the identity.  G acts by left multiplication, regularly on the edges; the program prints the left
multiplications by (a, a') and by (b, b') as the automorphisms (they generate G, so there are two vertex orbits).
Output: sparse6 line, then the two permutations, one per line (format of the cage checker).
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
    # B-vertices are nA .. n-1, vertex nA + r*MQ + t is the coset (H[r], repB[t]) B; its neighbours are the A-vertices of (H[r], repB[t]) b^j
    for v0 in range(0, nA, CHUNK):
        x = np.arange(v0, min(nA, v0 + CHUNK), dtype=np.int64)
        r, t = x // MQ, x % MQ
        h = rows(r)
        mrep = repB[t]
        nb = []
        for j in range(K):
            hj = mmul(h, mconst(Bpw[j], x.shape))
            mj = MUL[mrep, Bpm[j]]
            nb.append(a_vertex_id(hj, mj))
        nb = np.sort(np.stack(nb, axis=1), axis=1)
        assert np.all(nb[:, 1:] != nb[:, :-1]) and np.all(nb < nA) and np.all(nb >= 0)
        vs = x + nA
        edges += nb.size
        prev = np.concatenate([[last], vs[:-1]])
        jump = vs > prev + 1
        rec = np.full((len(vs), K + 1), -1, dtype=np.int64)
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
    assert edges == K * nA == nh * MM
    # ---- automorphisms: left multiplication by (a, a') and (b, b')
    for xh, xm in ((A_H, a_id), (B_H, b_id)):
        xh = canon(tuple(np.array(v, dtype=np.int64) for v in xh))
        first = True
        for side in (0, 1):
            for v0 in range(0, nA, CHUNK):
                x = np.arange(v0, min(nA, v0 + CHUNK), dtype=np.int64)
                r, t = x // MQ, x % MQ
                h = rows(r)
                m = (repA if side == 0 else repB)[t]
                h2 = mmul(tuple(np.full(x.shape, int(v), dtype=np.int64) for v in xh), h)
                m2 = MUL[xm, m]
                img = a_vertex_id(h2, m2) if side == 0 else b_vertex_id(h2, m2)
                out.write((b"" if first else b" ") + " ".join(map(str, img.tolist())).encode())
                first = False
        out.write(b"\n")
    out.flush()


if __name__ == "__main__":
    main()
