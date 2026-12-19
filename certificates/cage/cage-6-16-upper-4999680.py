"""A (6, 16)-graph on 4,999,680 vertices: the Lubotzky-Phillips-Sarnak graph X^{5,217}.

The six quaternions of norm 5 with a0 odd and positive and a1, a2, a3 even,
1 +- 2i, 1 +- 2j, 1 +- 2k, are mapped into PGL(2, F_l) for l = 7 and l = 31
(Lubotzky, Phillips and Sarnak, Combinatorica 8 (1988), with the modulus
217 = 7 * 31 composite). The vertices are the group
PGL(2, 7) x PSL(2, 31) (5 is a non-square mod 7 and a square mod 31, so the
images generate PGL(2, 7) and PSL(2, 31)), numbered by the position of each
factor's normalized matrix in sorted order, and x is joined to x s for the six
generators s. Prints the graph in sparse6 on one line, then the left
multiplications x -> s x by the three generators 1 + 2i, 1 + 2j, 1 + 2k, one
per line, which are automorphisms and generate a group transitive on the
vertices.

Run with other arguments (p, then the primes) to build the same kind of graph
for another modulus, as used for the smaller test instances.
"""
import sys

import numpy as np

P = 5
PRIMES = (7, 31)
VERTICES = 4999680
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


def build(p, primes):
    gens = quaternions(p)
    assert len(gens) == p + 1
    factors = [Factor(l, legendre(p, l) == 1) for l in primes]
    # At most one factor PGL(2, l): then the group generated is the whole product
    assert sum(legendre(p, l) != 1 for l in primes) <= 1
    sizes = [len(f.elements) for f in factors]
    strides = [int(np.prod(sizes[i + 1:], dtype=np.int64)) for i in range(len(sizes))]
    n = int(np.prod(sizes, dtype=np.int64))
    right = [[f.right(matrix(q, f.l)) for f in factors] for q in gens]
    # One of each pair q, conj(q): the first nonzero of a1, a2, a3 positive
    reps = [q for q in gens if next(t for t in q[1:] if t) > 0]
    left = [[f.left(matrix(q, f.l)) for f in factors] for q in reps]
    return n, sizes, strides, right, left


def digits(v, sizes, strides):
    return [(v // st) % sz for sz, st in zip(sizes, strides)]


def apply(perms, dig, strides):
    out = np.zeros(len(dig[0]), dtype=np.int64)
    for perm, x, st in zip(perms, dig, strides):
        out += perm[x] * st
    return out


def connected(n, sizes, strides, right):
    """Check that the graph is connected, by spreading least labels."""
    label = np.arange(n, dtype=np.int64)
    dig = digits(np.arange(n, dtype=np.int64), sizes, strides)
    nbrs = [apply(perm, dig, strides).astype(np.int32) for perm in right]
    del dig
    while True:
        new = label.copy()
        for nb in nbrs:
            np.minimum(new, label[nb], out=new)
        new = new[new]
        if np.array_equal(new, label):
            break
        label = new
    return bool(np.all(label == 0))


def sparse6(n, sizes, strides, right, out):
    """Write the graph in sparse6, vertex by vertex, each with its lower
    neighbors in increasing order (the standard encoding)."""
    width = max(1, (n - 1).bit_length())
    head = bytearray(b":")
    if n < 63:
        head.append(63 + n)
    elif n < 258048:
        head.append(126)
        head.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    top = 1 << width
    shifts = np.arange(width, -1, -1, dtype=np.int64)
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.int64)
    carry = np.zeros(0, dtype=np.uint8)
    last = 0
    edges = 0
    for v0 in range(0, n, CHUNK):
        v = np.arange(v0, min(n, v0 + CHUNK), dtype=np.int64)
        dig = digits(v, sizes, strides)
        nb = np.sort(np.stack([apply(perm, dig, strides) for perm in right], axis=1), axis=1)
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
    return edges


def permutation(n, sizes, strides, perms, out):
    for v0 in range(0, n, CHUNK):
        v = np.arange(v0, min(n, v0 + CHUNK), dtype=np.int64)
        images = apply(perms, digits(v, sizes, strides), strides)
        out.write((" " if v0 else "").encode() + " ".join(map(str, images.tolist())).encode())
    out.write(b"\n")


def main():
    if len(sys.argv) > 1:
        p, primes, expected = int(sys.argv[1]), tuple(int(t) for t in sys.argv[2:]), None
    else:
        p, primes, expected = P, PRIMES, VERTICES
    n, sizes, strides, right, left = build(p, primes)
    assert expected is None or n == expected
    assert connected(n, sizes, strides, right)
    out = sys.stdout.buffer
    edges = sparse6(n, sizes, strides, right, out)
    assert 2 * edges == (p + 1) * n
    for perms in left:
        permutation(n, sizes, strides, perms, out)
    out.flush()


if __name__ == "__main__":
    main()
