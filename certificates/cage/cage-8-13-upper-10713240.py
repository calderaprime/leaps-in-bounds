"""An (8, 13)-graph on 10,713,240 vertices: the (8, 14) octahedral Cayley graph with a fiber spliced out.

The quaternion algebra (-1, -1) over K = Q(sqrt2) is ramified only at the two infinite places; its maximal
order is the Z[sqrt2]-span of the binary octahedral group (48 units: the 24 Hurwitz units and the
(+-1 +- u)/sqrt2, (+-u +- v)/sqrt2 for u, v in {1, i, j, k}), of class number one. The eight elements
sqrt2/2 + e1 (1 + sqrt2/2) i + e2 u (e1, e2 = +-1, u = j, k) have norm 3 + sqrt2, a prime of norm 7, are
closed under conjugation (the conjugate of (e1, u, e2) is (-e1, u, -e2)) and take the vertex of the
8-regular tree fixed by the units to its eight neighbours, so they generate a group acting simply
transitively on the tree, as the Lubotzky-Phillips-Sarnak generators do. Reduced modulo the composite
ideal 3 * P31 of Z[sqrt2], P31 = (31, sqrt2 - 23), by the Chinese remainder theorem: Z[sqrt2]/3 = F_9
(sqrt2 -> a square root of 2 = -1) and Z[sqrt2]/P31 = F_31 (sqrt2 -> 23); quaternions map to 2 x 2 matrices
by i -> ((0, 1), (-1, 0)), j -> ((x, y), (y, -x)) with x^2 + y^2 = -1, k = i j. 3 + sqrt2 is a square in
F_9 and a non-square mod P31 (26), so the images generate PSL(2, 9) x PGL(2, 31), of order
360 * 29760 = 10713600 (PSL(2, 9) = A6 and PSL(2, 31) are non-isomorphic simple groups). The Cayley graph is
bipartite, of girth 14. An element (u0, v0, ..., u3, v3) has coordinates (u_t + v_t sqrt2)/4 on 1, i, j, k.

The graph here is that Cayley graph X with the 360 vertices of the normal subgroup N = PSL(2, 9) x {1}
spliced out: each n in N is deleted and its neighbours n s and n s^-1 are joined, for the four inverse pairs
of generators. N is the kernel of the projection onto PGL(2, 31), whose Cayley graph on the eight images
has girth 8, so distinct elements of N are at distance at least 8 in X. A cycle through one new edge comes
from a cycle of X through a deleted vertex, shortened by 1, so has length at least 13; a cycle through new
edges at two deleted vertices has length at least 2 + 2 * 6 = 14; two new edges at one deleted vertex give
at least 2 + 2 * 12. So the girth is at least 13, and the checker finds 13. Every other vertex keeps
degree 8. Prints the graph in sparse6 (the vertices not in N, in order), then automorphisms: left
multiplication by (s, 1) for three generators s (their images generate PSL(2, 9)), and conjugation by the
units (1 + i)/sqrt2 and j, which permute the generators and commute with inversion.
"""
import sys

import numpy as np

CHUNK = 1 << 16

# (p, degree of the field, image of sqrt2, PSL rather than PGL)
FACTORS = [(3, 2, 4, True), (31, 1, 23, False)]
COUPLED = False
ORDER = 10713600
VERTICES = 10713240
GENERATORS = [(0, 2, 4, 2, 4, 0, 0, 0),
              (0, 2, 4, 2, -4, 0, 0, 0),
              (0, 2, 4, 2, 0, 0, 4, 0),
              (0, 2, 4, 2, 0, 0, -4, 0),
              (0, 2, -4, -2, 4, 0, 0, 0),
              (0, 2, -4, -2, -4, 0, 0, 0),
              (0, 2, -4, -2, 0, 0, 4, 0),
              (0, 2, -4, -2, 0, 0, -4, 0)]
SPLICE = {"kernel_of": 1, "pairs": [(0, 5), (1, 4), (2, 7), (3, 6)], "kernel_words": [(0,), (1,), (2,)],
          "units": [(0, 2, 0, 2, 0, 0, 0, 0), (0, 0, 0, 0, 4, 0, 0, 0)]}
DROP = None
ODD_FACTOR = 1
AUTO_WORDS = []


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
    """The quaternion X = (u0, v0, ..., u3, v3), with coordinates (u_t + v_t sqrt2)/4 on 1, i, j, k, in M_2(F):
    i -> ((0, 1), (-1, 0)), j -> ((x, y), (y, -x)), k = i j -> ((y, -x), (-x, -y)), with x^2 + y^2 = -1
    for the least such (x, y), and sqrt2 -> the given square root of 2 in F."""
    M, A, n = F.mul, F.add, F.neg
    half = F.inv[4 % F.p]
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

    def mats(X):
        return [icosian_matrix(X, F, f[2]) for F, f in zip(fields, FACTORS)]

    right = [[f.right(m) for f, m in zip(factors, mats(X))] for X in GENERATORS]
    left = [[f.left(m) for f, m in zip(factors, mats(X))] for X in GENERATORS]
    # inv[j]: the generator equal to the inverse of generator j (its conjugate, up to a scalar)
    one = [f.one for f in factors]
    inv = [next(i for i in range(len(GENERATORS)) if all(r[i][rj[o]] == o for r, rj, o in
                                                          zip(zip(*right), right[j], one)))
           for j in range(len(GENERATORS))]
    autos = []
    v = np.arange(G.n, dtype=np.int64)
    if SPLICE is None:
        keep = np.ones(G.n, dtype=bool)
        for word in AUTO_WORDS:
            perms = [np.arange(len(f.elements)) for f in factors]
            for j in word:
                perms = [left[j][t][perms[t]] for t in range(2)]
            autos.append(perms)
    else:
        kernel_of = SPLICE["kernel_of"]
        ia, ib = G.digits(v)
        keep = (ia if kernel_of == 0 else ib) != factors[kernel_of].one
        other = 1 - kernel_of
        # Left multiplication by elements of H, the kernel of the projection onto factor kernel_of:
        # the other coordinate of the given words in the generators, 1 in that factor
        for word in SPLICE["kernel_words"]:
            perm = np.arange(len(factors[other].elements))
            for j in word:
                perm = left[j][other][perm]
            autos.append([np.arange(len(factors[0].elements)), perm] if other == 1
                         else [perm, np.arange(len(factors[1].elements))])
        # Conjugation x -> u x u^-1 by the given units, which permute the generators and the pairs
        for u in SPLICE["units"]:
            autos.append([f.left(m)[f.right(icosian_matrix(conjugate(u), F, ff[2]))]
                          for f, m, F, ff in zip(factors, mats(u), fields, FACTORS)])
    newindex = np.cumsum(keep) - 1
    return G, right, inv, keep, newindex, autos


def neighbors(G, right, inv, keep, v):
    """Neighbors of the vertices v (all kept): v s for each generator s; if v s = h was deleted,
    with v = h s', then h mu(s') instead. With DROP, the edges v -- v s for s = generator DROP and v
    on the even side (determinant a square in factor ODD_FACTOR) are left out: a perfect matching."""
    if DROP is not None:
        ia, ib = G.digits(v)
        even = (ia, ib)[ODD_FACTOR] < (G.A, G.B)[ODD_FACTOR].half
        out = np.stack([G.apply(right[j], v) for j in range(len(right))], axis=1)
        drop = np.where(even, DROP, inv[DROP])
        keepcol = np.arange(len(right))[None, :] != drop[:, None]
        return out[keepcol].reshape(len(v), len(right) - 1)
    cols = []
    for j in range(len(right)):
        w = G.apply(right[j], v)
        bad = ~keep[w]
        if bad.any():
            partner = dict(SPLICE["pairs"] + [(b, a) for a, b in SPLICE["pairs"]])[inv[j]]
            w[bad] = G.apply(right[partner], w[bad])
        cols.append(w)
    nb = np.stack(cols, axis=1)
    assert keep[nb].all()
    return nb


def sparse6(G, right, inv, keep, newindex, out):
    """Write the graph in sparse6: vertex by vertex, each with its lower neighbors in increasing order."""
    m = int(keep.sum())
    width = max(1, (m - 1).bit_length())
    head = bytearray(b":")
    if m < 63:
        head.append(63 + m)
    elif m < 258048:
        head.append(126)
        head.extend(63 + ((m >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((m >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    top = 1 << width
    shifts = np.arange(width, -1, -1, dtype=np.int64)
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.int64)
    carry = np.zeros(0, dtype=np.uint8)
    last = edges = 0
    for v0 in range(0, G.n, CHUNK):
        old = np.arange(v0, min(G.n, v0 + CHUNK), dtype=np.int64)
        old = old[keep[old]]
        if not len(old):
            continue
        v = newindex[old]
        nb = np.sort(newindex[neighbors(G, right, inv, keep, old)], axis=1)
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
    return m, edges


def permutation(G, perms, keep, newindex, out):
    first = True
    for v0 in range(0, G.n, CHUNK):
        old = np.arange(v0, min(G.n, v0 + CHUNK), dtype=np.int64)
        old = old[keep[old]]
        if not len(old):
            continue
        images = G.apply(perms, old)
        assert keep[images].all()
        out.write((b"" if first else b" ") + " ".join(map(str, newindex[images].tolist())).encode())
        first = False
    out.write(b"\n")


def main():
    G, right, inv, keep, newindex, autos = setup()
    out = sys.stdout.buffer
    m, edges = sparse6(G, right, inv, keep, newindex, out)
    assert m == VERTICES and 2 * edges == (len(GENERATORS) - (DROP is not None)) * m
    for perms in autos:
        permutation(G, perms, keep, newindex, out)
    out.flush()


if __name__ == "__main__":
    main()
