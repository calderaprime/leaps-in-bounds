"""A 17-regular graph of girth 11 on 2,232,832 vertices, by excision from the incidence graph of the split Cayley
hexagon H(16) (17-regular, girth 12, 2,236,962 vertices), which this program builds itself.

H(q): the points are the points of the quadric a^2+be+cf+dg=0 of PG(6,q), the lines are the lines of the quadric
through a point p whose other points x satisfy the eight linear equations in `directions` (the octonion cross
product p x x = 0).  GF(16) = GF(2)[t]/(t^4+t+1), an element is the integer of its bits.

v = the line <e_c, e_g>.  Deleted: every vertex within distance 2 of v, and the vertices at distance 3 from v that
lie behind the 15 points <e_c + lam e_g>, lam != 0: 16^3 + 2*16 + 2 = 4,130 vertices.  Every vertex that loses a
neighbour (61,952 of them) loses exactly one, so pairing these vertices gives a 17-regular graph.  Each pair lies in
one "group" (the 16 other neighbours of one deleted vertex):
  * behind <e_c + lam e_g> (lines at distance 4 from v): x is paired with z(x), z = the long root elation
    I + lam (E_cd + E_gf) of G2(16), which fixes every vertex within distance 3 of v;
  * behind <e_c> and <e_g> (points at distance 3 from v): a matching invariant under the unipotent radical Q of
    the stabiliser of v and under the Frobenius map, given by one pair for each of the two points and its orbit.

Why the girth is 11.  A cycle without new edges lies in H(16), so has length at least 12.  The two ends of a new
edge are neighbours of one deleted vertex, so every path between them in the rest has length at least 10, and a
cycle with one new edge has length at least 11.  Two new edges of different groups: the paths between their ends
that run through the deleted tree have length at most 7, so the other paths have length at least 5 (at least 9 + 1
for two edges), except for two groups behind different points lam, lam' (tree paths of length 8).  There a path of
length 4 joins x and x' only if x' is the projection of x, a map that commutes with every z (z fixes both groups'
parents); so if x -> x' and z(x) -> z'(x') were both such paths then z = z', that is, lam = lam'.  So the cycle
x ... x' = z'x' ... z x = x has length at least 2 + 4 + 5 = 11.  Three or more new edges give at least 3 + 3*4.

Output: the graph in sparse6, then five automorphisms (the Frobenius map and the root elements of Q at a normal
basis element), which have 17 orbits on the vertices."""
import sys
import numpy as np

Q = 16
A, B, C, D, E, F, G = range(7)

# ---- GF(16)
ADD = np.array([[x ^ y for y in range(Q)] for x in range(Q)], dtype=np.uint8)


def _mult(x, y):
    r = 0
    for i in range(4):
        if y >> i & 1:
            r ^= x << i
    for i in range(6, 3, -1):
        if r >> i & 1:
            r ^= 0b10011 << (i - 4)
    return r


MUL = np.array([[_mult(x, y) for y in range(Q)] for x in range(Q)], dtype=np.uint8)
INV = np.array([0] + [int(np.nonzero(MUL[x] == 1)[0][0]) for x in range(1, Q)], dtype=np.uint8)


def normalize(V):
    lead = V[np.arange(len(V)), np.argmax(V != 0, axis=1)]
    return MUL[INV[lead][:, None], V]


def key(V):
    pv = np.argmax(V != 0, axis=1)
    k = np.zeros(len(V), dtype=np.int64)
    for i in range(1, 7):
        k = k * Q + np.where(i > pv, V[:, i], 0)
    return k + pv.astype(np.int64) * Q**6


def build_points():
    out = []
    for pv in range(7):
        free = 6 - pv
        head = min(2, free)
        rest = free - head
        tail = np.indices((Q,) * rest, dtype=np.uint8).reshape(rest, -1).T if rest else np.zeros((1, 0), np.uint8)
        for h in range(Q**head):
            block = np.zeros((len(tail), 7), dtype=np.uint8)
            block[:, pv] = 1
            x = h
            for i in range(head - 1, -1, -1):
                block[:, pv + 1 + i] = x % Q
                x //= Q
            if rest:
                block[:, pv + 1 + head:] = tail
            a, b, c, d, e, f, g = block.T
            val = ADD[ADD[MUL[a, a], MUL[b, e]], ADD[MUL[c, f], MUL[d, g]]]
            block = block[val == 0]
            if len(block):
                out.append(block)
    return np.concatenate(out)


def directions(P):
    """the Q+1 other-point directions of the lines on each point of P (char 2, so -x = x)"""
    n = len(P)
    a, b, c, d, e, f, g = P.T
    z = np.zeros(n, dtype=np.uint8)
    unit = np.zeros((n, 7), dtype=np.uint8)
    unit[np.arange(n), np.argmax(P == 1, axis=1)] = 1
    rows = [[a, z, z, z, b, c, d], [b, a, z, z, z, g, f], [c, z, a, z, g, z, e], [d, z, z, a, f, e, z],
            [e, z, d, c, a, z, z], [f, d, z, b, z, a, z], [g, c, b, z, z, z, a], [a, e, f, g, z, z, z]]
    R = np.stack([np.stack(r, axis=1) for r in rows] + [unit], axis=1).copy()
    h = np.zeros(n, dtype=np.int64)
    pivot = np.full((n, 7), -1, dtype=np.int64)
    idx = np.arange(n)
    for j in range(7):
        cand = (R[:, :, j] != 0) & (np.arange(9)[None, :] >= h[:, None])
        w = idx[cand.any(axis=1)]
        if not len(w):
            continue
        src = np.argmax(cand[w], axis=1)
        hw = h[w]
        row = R[w, src].copy()
        R[w, src] = R[w, hw]
        row = MUL[INV[row[:, j]][:, None], row]
        R[w, hw] = row
        fac = R[w, :, j].copy()
        fac[np.arange(len(w)), hw] = 0
        R[w] = ADD[R[w], MUL[fac[:, :, None], row[:, None, :]]]
        pivot[w, j] = hw
        h[w] += 1
    assert np.all(h == 5)
    free = np.nonzero(pivot < 0)[1].reshape(n, 2)
    basis = []
    for s in range(2):
        fr = free[:, s]
        x = np.zeros((n, 7), dtype=np.uint8)
        x[idx, fr] = 1
        for j in range(7):
            w = idx[pivot[:, j] >= 0]
            x[w, j] = R[w, pivot[w, j], fr[w]]
        basis.append(x)
    t = np.arange(Q, dtype=np.uint8)
    out = np.empty((n, Q + 1, 7), dtype=np.uint8)
    out[:, 0] = basis[1]
    out[:, 1:] = ADD[basis[0][:, None, :], MUL[t[None, :, None], basis[1][:, None, :]]]
    return out


class Hexagon:
    def __init__(self):
        self.pts = build_points()
        m = self.m = len(self.pts)
        assert m == (Q**6 - 1) // (Q - 1)
        self.keys = key(self.pts)
        assert np.all(np.diff(self.keys) > 0)
        L = np.empty((m, Q + 1), dtype=np.int32)
        count = 0
        t = np.arange(Q, dtype=np.uint8)
        for lo in range(0, m, 20000):
            P = self.pts[lo:lo + 20000]
            d = directions(P)
            pv = np.argmax(P != 0, axis=1)
            pd = np.argmax(d != 0, axis=2)
            # record a line at its least point
            bi, di = np.nonzero((pd > pv[:, None]) & (np.take_along_axis(P, pd, axis=1) == 0))
            d = normalize(d[bi, di])
            p = P[bi]
            on = ADD[p[:, None, :], MUL[t[None, :, None], d[:, None, :]]]
            ids = np.empty((len(p), Q + 1), dtype=np.int32)
            ids[:, :Q] = self.index(on.reshape(-1, 7)).reshape(len(p), Q)
            ids[:, Q] = self.index(d)
            ids.sort(axis=1)
            assert np.all(ids[:, 0] == lo + bi)
            L[count:count + len(p)] = ids
            count += len(p)
        assert count == m
        lk = L[:, 0].astype(np.int64) * m + L[:, 1]
        order = np.argsort(lk)
        self.linekey = lk[order]
        assert np.all(np.diff(self.linekey) > 0)
        N = np.empty((2 * m, Q + 1), dtype=np.int32)
        N[m:] = L[order]
        del L, lk, order
        flat = N[m:].ravel()
        assert np.all(np.bincount(flat, minlength=m) == Q + 1)
        order = np.argsort(flat, kind="stable")
        order //= Q + 1
        N[:m] = order.reshape(m, Q + 1)
        N[:m] += m
        del order, flat
        self.N = N                       # neighbours: points 0..m-1, then lines m..2m-1

    def index(self, V):
        k = key(V)
        i = np.searchsorted(self.keys, k)
        assert np.all(self.keys[i] == k)
        return i.astype(np.int32)

    def point_images(self, ids, matrix=None, frob=False):
        P = self.pts[ids]
        if frob:
            V = MUL[P, P]
        else:
            V = np.zeros_like(P)
            for i in range(7):
                for j in range(7):
                    if matrix[i, j]:
                        V[:, i] = ADD[V[:, i], MUL[matrix[i, j], P[:, j]]]
        a, b, c, d, e, f, g = V.T
        assert not np.any(ADD[ADD[MUL[a, a], MUL[b, e]], ADD[MUL[c, f], MUL[d, g]]])
        return self.index(normalize(V))

    def images(self, vertices, matrix=None, frob=False):
        """images of the given vertices (points and lines) under a collineation"""
        m = self.m
        out = np.empty(len(vertices), dtype=np.int32)
        pt = vertices < m
        where = np.nonzero(pt)[0]
        for lo in range(0, len(where), 100000):
            w = where[lo:lo + 100000]
            out[w] = self.point_images(vertices[w], matrix, frob)
        where = np.nonzero(~pt)[0]
        for lo in range(0, len(where), 50000):
            w = where[lo:lo + 50000]
            on = self.N[vertices[w]]
            W = np.sort(self.point_images(on.ravel(), matrix, frob).reshape(on.shape), axis=1)
            k = W[:, 0].astype(np.int64) * m + W[:, 1]
            i = np.searchsorted(self.linekey, k)
            assert np.all(self.linekey[i] == k) and np.array_equal(self.N[m + i], W)
            out[w] = m + i
        return out


# root elements of G2 in these coordinates, in characteristic 2: the entries that are t, and those that are t^2
ROOTS = {(1, 2): ([(C, D), (G, F)], []), (-1, 1): ([(C, B), (E, F)], []), (2, 1): ([(G, E), (B, D)], []),
         (0, 1): ([(A, F), (G, B), (E, D)], [(C, F)]), (1, 1): ([(A, D), (C, E), (B, F)], [(G, D)])}


def root(r, t):
    M = np.eye(7, dtype=np.uint8)
    once, twice = ROOTS[r]
    for x in once:
        M[x] = t
    for x in twice:
        M[x] = MUL[t, t]
    return M


Q_ROOTS = [(0, 1), (1, 1), (-1, 1), (2, 1)]
SHALLOW_SEEDS = {0: (1113872, 1118208), -1: (1048320, 1048321)}
BETA = 8                                 # a normal basis element of GF(16) over GF(2)


def encode_sparse6(out, n, M):
    """M: (n, k) neighbour array with sorted rows"""
    w = max(1, (n - 1).bit_length())
    head = bytearray(b":")
    head.extend((126, 126))
    head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    carry = np.zeros(0, dtype=np.uint8)
    previous = 0
    powers = np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
    for lo in range(0, n, 40000):
        rows = M[lo:lo + 40000]
        r, c = np.nonzero(rows < np.arange(lo, lo + len(rows))[:, None])
        if not len(r):
            continue
        v = r.astype(np.int64) + lo
        u = rows[r, c].astype(np.int64)
        before = np.concatenate([[previous], v[:-1]])
        previous = int(v[-1])
        jump = v - before
        size = 1 + (jump > 1)
        at = np.cumsum(size) - size
        items = np.zeros(int(size.sum()), dtype=np.int64)
        last = at + size - 1
        items[last] = ((jump == 1).astype(np.int64) << w) | u
        far = jump > 1
        items[at[far]] = (1 << w) | v[far]
        bits = ((items[:, None] >> np.arange(w, -1, -1)) & 1).astype(np.uint8).ravel()
        bits = np.concatenate([carry, bits])
        whole = len(bits) // 6 * 6
        carry = bits[whole:].copy()
        out.write((bits[:whole].reshape(-1, 6) @ powers + 63).astype(np.uint8).tobytes())
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), dtype=np.uint8)])
        out.write(bytes([int(bits @ powers) + 63]))
    out.write(b"\n")


def main():
    H = Hexagon()
    m, N = H.m, H.N
    n = 2 * m
    e_c = int(H.index(np.array([[0, 0, 1, 0, 0, 0, 0]], dtype=np.uint8))[0])
    e_g = int(H.index(np.array([[0, 0, 0, 0, 0, 0, 1]], dtype=np.uint8))[0])
    both = np.intersect1d(N[e_c], N[e_g])
    assert len(both) == 1
    v = int(both[0])

    # breadth-first search to distance 4 from v; branch = the parameter of the point of v on the way
    dist = np.full(n, -1, dtype=np.int8)
    branch = np.full(n, -9, dtype=np.int8)
    parent = np.full(n, -1, dtype=np.int32)
    dist[v] = 0
    for p in N[v]:
        x = H.pts[p]
        assert not x[[A, B, D, E, F]].any()
        dist[p] = 1
        parent[p] = v
        branch[p] = MUL[x[G], INV[x[C]]] if x[C] and x[G] else (0 if x[C] else -1)
    for k in (2, 3, 4):
        front = np.nonzero(dist == k - 1)[0]
        nb = N[front]
        src = np.repeat(front, Q + 1)
        nb = nb.ravel()
        new = dist[nb] < 0
        nb, src = nb[new], src[new]
        assert len(np.unique(nb)) == len(nb)
        dist[nb] = k
        parent[nb] = src
        branch[nb] = branch[src]
    removed = ((dist >= 0) & (dist <= 2)) | ((dist == 3) & (branch > 0))
    assert removed.sum() == Q**3 + 2 * Q + 2
    stub = np.zeros(n, dtype=bool)
    stub[N[removed].ravel()] = True
    stub &= ~removed

    partner = np.full(n, -1, dtype=np.int32)
    for lam in range(1, Q):
        s = np.nonzero(stub & (dist == 4) & (branch == lam))[0]
        assert len(s) == Q**3
        img = H.images(s, root((1, 2), lam))
        assert np.all(img != s) and np.all(parent[img] == parent[s])
        partner[s] = img
    # the two shallow matchings: orbits of one pair under Q and the Frobenius map
    g = 2
    powers_of_g = [1]
    for _ in range(Q - 2):
        powers_of_g.append(int(MUL[powers_of_g[-1], g]))
    gens = [root(r, t) for r in Q_ROOTS for t in powers_of_g[:4]]
    for lam in (0, -1):
        s = np.nonzero(stub & (dist == 3) & (branch == lam))[0]
        assert len(s) == Q * Q
        pos = {int(x): i for i, x in enumerate(s)}
        tables = [H.images(s, frob=True)] + [H.images(s, M) for M in gens]
        tables = [[pos[int(y)] for y in t] for t in tables]
        first = tuple(sorted(pos[y] for y in SHALLOW_SEEDS[lam]))
        pairs, todo = {first}, [first]
        while todo:
            x, y = todo.pop()
            for t in tables:
                e = (t[x], t[y]) if t[x] < t[y] else (t[y], t[x])
                if e not in pairs:
                    pairs.add(e)
                    todo.append(e)
        assert len(pairs) == Q * Q // 2 and len({z for p in pairs for z in p}) == Q * Q
        for x, y in pairs:
            partner[s[x]], partner[s[y]] = s[y], s[x]
    s = np.nonzero(stub)[0]
    assert len(s) == 61952 and np.all(partner[s] >= 0) and np.all(partner[partner[s]] == s)
    assert np.all(parent[partner[s]] == parent[s])

    # the new graph on the vertices left, numbered in order
    keep = np.nonzero(~removed)[0]
    nn = len(keep)
    assert nn == 2232832
    newid = np.full(n, -1, dtype=np.int32)
    newid[keep] = np.arange(nn)
    M = np.empty((nn, Q + 1), dtype=np.int32)
    for lo in range(0, nn, 200000):
        old = keep[lo:lo + 200000]
        row = N[old]
        gone = removed[row]
        assert np.array_equal(gone.sum(axis=1), stub[old].astype(np.int64))
        has = gone.any(axis=1)
        row[gone] = partner[old][has]
        row = newid[row]
        assert row.min() >= 0
        row.sort(axis=1)
        assert np.all(np.diff(row, axis=1) > 0)
        M[lo:lo + 200000] = row
    del dist, branch, parent, partner, stub, removed
    out = sys.stdout.buffer
    encode_sparse6(out, nn, M)
    del M
    # five automorphisms
    autos = [dict(frob=True)] + [dict(matrix=root(r, BETA)) for r in Q_ROOTS]
    for kw in autos:
        perm = newid[H.images(keep, **kw)]
        assert perm.min() >= 0
        for lo in range(0, nn, 200000):
            out.write((" " if lo else "").encode() + " ".join(map(str, perm[lo:lo + 200000].tolist())).encode())
        out.write(b"\n")


if __name__ == "__main__":
    main()
