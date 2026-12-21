"""A (6, 13)-graph on 471,900 vertices: a (6, 14)-graph with five orbits of vertices excised.

Step 1 builds X, the 6-regular graph of girth 14 on 475,200 vertices of the certificate cage-6-14-upper-475200:
the Cayley graph of the six icosahedral involutions phi j +- k, phi i +- j, i +- phi k modulo the composite ideal
3 * P11 of Z[phi], P11 = (11, phi - 4). Its group G is the index-2 subgroup of PGL(2, 9) x PGL(2, 11) of pairs
whose determinants are both squares or both non-squares (Z[phi]/3 = F_9, Z[phi]/P11 = F_11), of order 475200;
vertices are the elements of G, and v is joined to v s for the six generators s.

Step 2 uses the subgroup H = {1} x PSL(2, 11) of order 660, which acts on X by left multiplication, freely. For
each vertex t in DELETED_REPS it deletes the whole orbit H t (5 x 660 = 3300 vertices), and for each pair (a, b)
in ADDED_REPS it adds the edges (h a, h b), h in H. Each deleted vertex's six neighbours are joined in three
pairs, so the graph stays 6-regular.

Output: the graph on the 471,900 remaining vertices (renumbered in increasing order) in sparse6, then the left
multiplications by two generators of H, which are automorphisms of it.
"""
import sys

import numpy as np

CHUNK = 1 << 16

# (p, degree of the field, image of phi, PSL rather than PGL)
FACTORS = [(3, 2, 3, False), (11, 1, 4, False)]
COUPLED = True
ORDER = 475200
VERTICES = 471900
# an icosian with coordinates (u_t + v_t phi)/2 on 1, i, j, k is written (u0, v0, ..., u3, v3)
GENERATORS = [(0, 0, 0, 0, 0, 2, -2, 0), (0, 0, 0, 0, 0, 2, 2, 0), (0, 0, 0, 2, -2, 0, 0, 0),
              (0, 0, 0, 2, 2, 0, 0, 0), (0, 0, 2, 0, 0, 0, 0, -2), (0, 0, 2, 0, 0, 0, 0, 2)]
# two generators of PSL(2, 11), as matrices (a, b, c, d)
H_GENERATORS = [(1, 1, 0, 1), (0, 10, 1, 0)]

DELETED_REPS = (
    14520, 155100, 207240, 143880, 52800,
)

ADDED_REPS = (
    (384457, 273399), (446204, 383752), (272828, 448714), (251797, 456968), (324764, 469834), (316299, 243832),
    (296017, 368572), (254144, 363908), (291879, 244774), (251137, 323444), (470168, 327519), (249112, 467194),
    (437917, 321994), (415844, 428499), (404168, 319072),
)


class Field:
    """F_p (deg 1) or F_p^2 = F_p[t]/(t^2 - t - 1) (deg 2), with a + b t coded a + p b."""

    def __init__(self, p, deg):
        self.p, self.q = p, p ** deg
        q = self.q
        a, b = np.arange(q) % p, np.arange(q) // p
        A, B, C, D = a[:, None], b[:, None], a[None, :], b[None, :]
        self.add = ((A + C) % p + p * ((B + D) % p)).astype(np.int64)
        # (a + b t)(c + d t) = (ac + bd) + (ad + bc + bd) t, as t^2 = t + 1
        self.mul = ((A * C + B * D) % p + p * ((A * D + B * C + B * D) % p)).astype(np.int64)
        self.neg = ((-a) % p + p * ((-b) % p)).astype(np.int64)
        self.inv = np.zeros(q, dtype=np.int64)
        for x in range(1, q):
            self.inv[x] = int(np.flatnonzero(self.mul[x] == 1)[0])
        self.square = np.zeros(q, dtype=bool)
        self.square[self.mul[np.arange(1, q), np.arange(1, q)]] = True

    def sub(self, x, y):
        return self.add[x, self.neg[y]]


class Factor:
    """PGL(2, F), or PSL(2, F) (the matrices of square determinant), modulo scalars: normalized
    matrices (first nonzero entry 1), numbered in order of (determinant a non-square, key)."""

    def __init__(self, F, special):
        self.F = F
        q = F.q
        r = np.arange(q, dtype=np.int64)
        b, c, d = (t.ravel() for t in np.meshgrid(r, r, r, indexing="ij"))
        c0, d0 = (t.ravel() for t in np.meshgrid(r, r, indexing="ij"))
        m = np.concatenate([np.stack([np.zeros_like(c0), np.ones_like(c0), c0, d0], axis=1),
                            np.stack([np.ones_like(b), b, c, d], axis=1)])
        det = self.det(m)
        keep = det != 0
        if special:
            keep &= F.square[det]
        m = m[keep]
        odd = ~F.square[self.det(m)]
        order = np.lexsort((self.key(m), odd))
        self.elements = m[order]
        self.half = int((~odd).sum())
        self.lookup = np.full(q ** 4, -1, dtype=np.int64)
        self.lookup[self.key(self.elements)] = np.arange(len(self.elements))
        self.one = int(self.index(np.array([[1, 0, 0, 1]]))[0])

    def det(self, m):
        F = self.F
        return F.sub(F.mul[m[:, 0], m[:, 3]], F.mul[m[:, 1], m[:, 2]])

    def key(self, m):
        q = self.F.q
        return ((m[:, 0] * q + m[:, 1]) * q + m[:, 2]) * q + m[:, 3]

    def index(self, m):
        F = self.F
        pivot = np.where(m[:, 0] != 0, m[:, 0], m[:, 1])
        m = F.mul[m, F.inv[pivot][:, None]]
        i = self.lookup[self.key(m)]
        assert np.all(i >= 0), "not in the group"
        return i

    def product(self, x, y):
        M, A = self.F.mul, self.F.add
        a, b, c, d = (x[:, t] for t in range(4))
        e, f, g, h = (y[:, t] for t in range(4))
        return np.stack([A[M[a, e], M[b, g]], A[M[a, f], M[b, h]], A[M[c, e], M[d, g]], A[M[c, f], M[d, h]]], axis=1)

    def right(self, s):
        """The permutation x -> x s of the elements."""
        return self.index(self.product(self.elements, np.broadcast_to(np.array(s), self.elements.shape)))

    def left(self, s):
        """The permutation x -> s x of the elements."""
        return self.index(self.product(np.broadcast_to(np.array(s), self.elements.shape), self.elements))


def icosian_matrix(X, F, phi):
    """The icosian X = (u0, v0, ..., u3, v3), with coordinates (u_t + v_t phi)/2 on 1, i, j, k, in M_2(F):
    i -> ((0, 1), (-1, 0)), j -> ((x, y), (y, -x)), k = i j -> ((y, -x), (-x, -y)), with x^2 + y^2 = -1
    for the least such (x, y), and phi -> the given root of t^2 - t - 1."""
    M, A, n = F.mul, F.add, F.neg
    half = F.inv[2 % F.p]
    a = [int(M[A[X[2 * t] % F.p, M[X[2 * t + 1] % F.p, phi]], half]) for t in range(4)]
    x, y = next((x, y) for x in range(F.q) for y in range(F.q) if A[A[M[x, x], M[y, y]], 1] == 0)
    return [int(A[a[0], A[M[a[2], x], M[a[3], y]]]), int(A[a[1], A[M[a[2], y], n[M[a[3], x]]]]),
            int(A[n[a[1]], A[M[a[2], y], n[M[a[3], x]]]]), int(A[a[0], A[n[M[a[2], x]], n[M[a[3], y]]]])]


def conjugate(X):
    return tuple(X[:2]) + tuple(-t for t in X[2:])


class Product:
    """The group G inside A x B: all of A x B, or, if coupled, the pairs whose determinants are both
    squares or both non-squares (index 2). Vertices are numbered by (parity, A rank, B rank)."""

    def __init__(self, A, B, coupled):
        self.A, self.B, self.coupled = A, B, coupled
        self.n = 2 * A.half * B.half if coupled else len(A.elements) * len(B.elements)

    def digits(self, v):
        A, B = self.A, self.B
        if self.coupled:
            hh = A.half * B.half
            par, r = v // hh, v % hh
            return par * A.half + r // B.half, par * B.half + r % B.half
        return v // len(B.elements), v % len(B.elements)

    def number(self, ia, ib):
        A, B = self.A, self.B
        if self.coupled:
            par = ia // A.half
            assert np.all(par == ib // B.half), "not in the group"
            return par * A.half * B.half + (ia % A.half) * B.half + ib % B.half
        return ia * len(B.elements) + ib

    def apply(self, perms, v):
        ia, ib = self.digits(v)
        return self.number(perms[0][ia], perms[1][ib])


def setup():
    fields = [Field(p, deg) for p, deg, phi, special in FACTORS]
    factors = [Factor(F, special) for F, (p, deg, phi, special) in zip(fields, FACTORS)]
    G = Product(factors[0], factors[1], COUPLED)
    assert G.n == ORDER
    right = [[f.right(icosian_matrix(X, F, ff[2])) for f, F, ff in zip(factors, fields, FACTORS)]
             for X in GENERATORS]
    return G, right


def excise(G, right):
    """The neighbour table of X with the H-orbits removed and the new edges put in."""
    A, B = G.A, G.B
    n = G.n
    v = np.arange(n, dtype=np.int64)
    table = np.stack([G.apply(r, v) for r in right], axis=1)
    # all of H = {1} x PSL(2, 11), as left multiplications of the second factor
    left = np.stack([B.left(m) for m in B.elements[:B.half]])
    assert len(left) == 660

    def orbit(t):
        ia, ib = G.digits(np.int64(t))
        return G.number(np.full(len(left), ia), left[:, ib])

    deleted = np.concatenate([orbit(t) for t in DELETED_REPS])
    keep = np.ones(n, dtype=bool)
    keep[deleted] = False
    assert int(keep.sum()) == VERTICES
    a = np.concatenate([orbit(x) for x, _ in ADDED_REPS])
    b = np.concatenate([orbit(y) for _, y in ADDED_REPS])
    assert keep[a].all() and keep[b].all()
    partner = np.full(n, -1, dtype=np.int64)
    partner[a] = b
    partner[b] = a
    # every kept vertex had at most one deleted neighbour, and exactly those vertices get a new neighbour
    lost = ~keep[table]
    assert np.all(lost[keep].sum(axis=1) == (partner[keep] >= 0))
    assert len(np.unique(np.concatenate([a, b]))) == 2 * len(a)
    table = np.where(lost, partner[:, None], table)
    return table, keep


def sparse6(table, m, out):
    """Write the graph with the m x 6 neighbour table in sparse6: vertex by vertex, lower neighbours in order."""
    width = max(1, (m - 1).bit_length())
    head = bytearray(b":~~")             # m >= 258048: the long form of the vertex count
    head.extend(63 + ((m >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    top = 1 << width
    shifts = np.arange(width, -1, -1, dtype=np.int64)
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.int64)
    carry = np.zeros(0, dtype=np.uint8)
    last = edges = 0
    for v0 in range(0, m, CHUNK):
        v = np.arange(v0, min(m, v0 + CHUNK), dtype=np.int64)
        nb = np.sort(table[v], axis=1)
        assert np.all(nb[:, 1:] != nb[:, :-1]) and np.all(nb != v[:, None]), "not a simple graph"
        lower = nb < v[:, None]
        has = lower.any(axis=1)
        vs, nb, lower = v[has], nb[has], lower[has]
        edges += int(lower.sum())
        if not len(vs):
            continue
        prev = np.concatenate([[last], vs[:-1]])
        jump = vs > prev + 1
        rec = np.full((len(vs), nb.shape[1] + 1), -1, dtype=np.int64)
        rec[jump, 0] = top | vs[jump]
        rec[:, 1:] = np.where(lower, nb, -1)
        rec[~jump, 1] |= top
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
    return edges


def main():
    G, right = setup()
    table, keep = excise(G, right)
    newindex = np.cumsum(keep) - 1
    old = np.flatnonzero(keep)
    table = newindex[table[old]]
    out = sys.stdout.buffer
    edges = sparse6(table, VERTICES, out)
    assert 2 * edges == len(GENERATORS) * VERTICES
    one = np.arange(len(G.A.elements))
    for m in H_GENERATORS:
        images = G.apply([one, G.B.left(m)], old)
        assert keep[images].all()
        out.write(" ".join(map(str, newindex[images].tolist())).encode() + b"\n")
    out.flush()


if __name__ == "__main__":
    main()
