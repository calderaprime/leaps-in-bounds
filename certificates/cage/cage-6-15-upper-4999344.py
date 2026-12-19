"""A (6, 15)-graph on 4,999,344 vertices: the LPS graph X^{5,217} with one fiber spliced out.

X = X^{5,217} (Lubotzky, Phillips and Sarnak, Combinatorica 8 (1988), with the
composite modulus 217 = 7 * 31) is the Cayley graph of G = PGL(2, 7) x PSL(2, 31)
with the six generators 1 +- 2i, 1 +- 2j, 1 +- 2k (quaternions of norm 5, mapped
into PGL(2, F_l) for l = 7, 31). It is 6-regular, bipartite, of girth 16.
H = PGL(2, 7) x {1} is the kernel of the projection of G onto PSL(2, 31), and
every element of H other than 1 is at distance at least 9 from 1, because the
quotient X^{5,31} = Cay(PSL(2, 31)) has girth 9. Delete the 336 vertices of H,
and for each h in H join h s to h s^-1 for the three generators s = 1 + 2i,
1 + 2j, 1 + 2k (Hashimoto's vertex splice, at every vertex of H at once). Each
other vertex keeps degree 6, and the result has girth exactly 15.

Prints the graph in sparse6 on one line (the vertices of G \\ H numbered in
order), then automorphisms, one per line: the left multiplications by
(1 + 2i, 1), (1 + 2j, 1), (1 + 2k, 1), which generate H, and the conjugations
by the unit quaternions 1 + i and 1 + i + j + k, which generate the rotation
group S4 of the cube that permutes the six generators.

Run with other arguments (p, then the primes; the last factor's kernel is
spliced out) to build the same kind of graph for another modulus.
"""
import sys

import numpy as np

P = 5
PRIMES = (7, 31)
VERTICES = 4999344
CHUNK = 1 << 16


def quaternions(p):
    """The quaternions a0 + a1 i + a2 j + a3 k of norm p with a0 odd and
    positive and a1, a2, a3 even, in lexicographic order."""
    r = int(p ** 0.5) + 1
    return [(a0, a1, a2, a3)
            for a0 in range(1, r + 1, 2)
            for a1 in range(-r, r + 1) for a2 in range(-r, r + 1) for a3 in range(-r, r + 1)
            if a1 % 2 == a2 % 2 == a3 % 2 == 0 and a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 == p]


def matrix(q, l):
    """Image of the quaternion q in M_2(F_l): i -> ((0, 1), (-1, 0)),
    j -> ((x, y), (y, -x)) with x^2 + y^2 = -1 for the least such (x, y),
    k = i j -> ((y, -x), (-x, -y))."""
    x, y = next((x, y) for x in range(l) for y in range(l) if (x * x + y * y + 1) % l == 0)
    a0, a1, a2, a3 = q
    return [(a0 + a2 * x + a3 * y) % l, (a1 + a2 * y - a3 * x) % l,
            (-a1 + a2 * y - a3 * x) % l, (a0 - a2 * x - a3 * y) % l]


class Factor:
    """PGL(2, l), or PSL(2, l) as the matrices of square determinant, modulo
    scalars: each element a normalized matrix (a, b, c, d), its first nonzero
    entry 1, numbered in order of the key ((a l + b) l + c) l + d."""

    def __init__(self, l, special):
        self.l = l
        self.inv = np.array([0] + [pow(t, -1, l) for t in range(1, l)], dtype=np.int64)
        r = np.arange(l, dtype=np.int64)
        b, c, d = (t.ravel() for t in np.meshgrid(r, r, r, indexing="ij"))
        top = np.stack([np.ones_like(b), b, c, d], axis=1)
        c0, d0 = (t.ravel() for t in np.meshgrid(r, r, indexing="ij"))
        bottom = np.stack([np.zeros_like(c0), np.ones_like(c0), c0, d0], axis=1)
        m = np.concatenate([bottom, top])
        det = (m[:, 0] * m[:, 3] - m[:, 1] * m[:, 2]) % l
        keep = det != 0
        if special:
            square = np.zeros(l, dtype=bool)
            square[(r * r) % l] = True
            keep &= square[det]
        self.elements = m[keep]
        self.keys = self.key(self.elements)
        assert np.all(np.diff(self.keys) > 0)

    def key(self, m):
        l = self.l
        return ((m[:, 0] * l + m[:, 1]) * l + m[:, 2]) * l + m[:, 3]

    def index(self, m):
        """Numbers of the elements given by matrices m (rows), normalizing them."""
        m = m % self.l
        pivot = np.where(m[:, 0] != 0, m[:, 0], m[:, 1])
        m = (m * self.inv[pivot][:, None]) % self.l
        keys = self.key(m)
        i = np.searchsorted(self.keys, keys)
        assert np.all(self.keys[np.minimum(i, len(self.keys) - 1)] == keys), "not in the group"
        return i

    def right(self, s):
        """The permutation x -> x s of the elements."""
        a, b, c, d = (self.elements[:, t] for t in range(4))
        e, f, g, h = s
        return self.index(np.stack([a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h], axis=1))

    def left(self, s):
        """The permutation x -> s x of the elements."""
        a, b, c, d = (self.elements[:, t] for t in range(4))
        e, f, g, h = s
        return self.index(np.stack([e * a + f * c, e * b + f * d, g * a + h * c, g * b + h * d], axis=1))


def legendre(a, l):
    return pow(a, (l - 1) // 2, l)


def digits(v, sizes, strides):
    return [(v // st) % sz for sz, st in zip(sizes, strides)]


def apply(perms, dig, strides):
    out = np.zeros(len(dig[0]), dtype=np.int64)
    for perm, x, st in zip(perms, dig, strides):
        out += perm[x] * st
    return out


def inverse(m):
    a, b, c, d = m
    return [d, -b, -c, a]


def setup(p, primes):
    gens = quaternions(p)
    assert len(gens) == p + 1
    factors = [Factor(l, legendre(p, l) == 1) for l in primes]
    assert sum(legendre(p, l) != 1 for l in primes) <= 1
    sizes = [len(f.elements) for f in factors]
    strides = [int(np.prod(sizes[i + 1:], dtype=np.int64)) for i in range(len(sizes))]
    n = int(np.prod(sizes, dtype=np.int64))
    right = [[f.right(matrix(q, f.l)) for f in factors] for q in gens]
    # H: the elements of G whose last coordinate is the identity
    last = factors[-1]
    one = int(last.index(np.array([[1, 0, 0, 1]], dtype=np.int64))[0])
    v = np.arange(n, dtype=np.int64)
    keep = (v // strides[-1]) % sizes[-1] != one
    newindex = np.cumsum(keep) - 1
    autos = []
    # Left multiplication by (s, 1, ..., 1) for s = 1 + 2i, 1 + 2j, 1 + 2k
    for q in [q for q in gens if next(t for t in q[1:] if t) > 0]:
        autos.append([f.left(matrix(q, f.l)) if i < len(factors) - 1 else np.arange(len(f.elements))
                      for i, f in enumerate(factors)])
    # Conjugation x -> u x u^-1 by the unit quaternions u = 1 + i and 1 + i + j + k
    for u in [(1, 1, 0, 0), (1, 1, 1, 1)]:
        autos.append([f.left(matrix(u, f.l))[f.right(inverse(matrix(u, f.l)))] for f in factors])
    return n, sizes, strides, right, keep, newindex, autos


def neighbors(v, sizes, strides, right, keep):
    """Neighbors of the vertices v (not in H) after the splice: v s, or v s s
    when v s is in H (if v = h t, the neighbor h = v t^-1 is replaced by h t^-1)."""
    dig = digits(v, sizes, strides)
    cols = []
    for perm in right:
        w = apply(perm, dig, strides)
        bad = ~keep[w]
        if bad.any():
            w[bad] = apply(perm, digits(w[bad], sizes, strides), strides)
        cols.append(w)
    nb = np.stack(cols, axis=1)
    assert keep[nb].all()
    return nb


def sparse6(n, sizes, strides, right, keep, newindex, out):
    """Write the spliced graph in sparse6, vertex by vertex (new numbering),
    each with its lower neighbors in increasing order."""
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
    last = 0
    edges = 0
    for v0 in range(0, n, CHUNK):
        old = np.arange(v0, min(n, v0 + CHUNK), dtype=np.int64)
        old = old[keep[old]]
        if not len(old):
            continue
        v = newindex[old]
        nb = np.sort(newindex[neighbors(old, sizes, strides, right, keep)], axis=1)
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
        bits = ((rec[:, None] >> shifts) & 1).astype(np.uint8).ravel()
        bits = np.concatenate([carry, bits])
        whole = len(bits) // 6 * 6
        chars = (bits[:whole].reshape(-1, 6) * weights).sum(axis=1) + 63
        out.write(chars.astype(np.uint8).tobytes())
        carry = bits[whole:]
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), dtype=np.uint8)])
        out.write(bytes([63 + int((bits * weights).sum())]))
    out.write(b"\n")
    return m, edges


def permutation(n, sizes, strides, perms, keep, newindex, out):
    first = True
    for v0 in range(0, n, CHUNK):
        old = np.arange(v0, min(n, v0 + CHUNK), dtype=np.int64)
        old = old[keep[old]]
        if not len(old):
            continue
        images = apply(perms, digits(old, sizes, strides), strides)
        assert keep[images].all()
        out.write((b"" if first else b" ") + " ".join(map(str, newindex[images].tolist())).encode())
        first = False
    out.write(b"\n")


def main():
    if len(sys.argv) > 1:
        p, primes, expected = int(sys.argv[1]), tuple(int(t) for t in sys.argv[2:]), None
    else:
        p, primes, expected = P, PRIMES, VERTICES
    n, sizes, strides, right, keep, newindex, autos = setup(p, primes)
    out = sys.stdout.buffer
    m, edges = sparse6(n, sizes, strides, right, keep, newindex, out)
    assert expected is None or m == expected
    assert 2 * edges == (p + 1) * m
    for perms in autos:
        permutation(n, sizes, strides, perms, keep, newindex, out)
    out.flush()


if __name__ == "__main__":
    main()
