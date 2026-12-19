"""An (8, 13)-graph on 9,095,592 vertices: a Cayley graph of PSL(2, 263) from the octahedral quaternion order over Q(sqrt2).

Let K = Q(sqrt2) and O the Z[sqrt2]-span of the binary octahedral group (48 units: the 24 Hurwitz units and the 24
elements (+-u +- v)/sqrt2, u, v in {1, i, j, k}); it is a maximal order in the quaternion algebra (-1, -1) over K,
ramified only at the two infinite places, of class number one. The eight elements
(1 + sqrt2/2) + (sqrt2/2)(e1 i + e2 j + e3 k), e1, e2, e3 = +-1, have norm (1 + sqrt2/2)^2 + 3/2 = 3 + sqrt2, a
prime of norm 7. They are closed under conjugation (conjugation flips all three signs) and take the vertex of
the 8-regular tree fixed by the units to its eight neighbours, so they generate a group acting simply
transitively on the tree, as the Lubotzky-Phillips-Sarnak generators do; the set is invariant under conjugation
by the 24 rotations of the cube, which are units of O. Reduce modulo the prime P = (263, sqrt2 - 153) of
Z[sqrt2] (153^2 = 2 mod 263), with i -> ((0, -1), (1, 0)), j -> ((u, v), (v, -u)), u^2 + v^2 = -1, k = i j. Each
generator has determinant 3 + 153 = 156 (times the square 16, from the scaling by 4 below), a square mod 263,
so the images lie in PSL(2, 263), of order 263 * (263^2 - 1) / 2 = 9095592, and generate it (the ball of
radius 6 has 156865 distinct elements, too many for any proper subgroup). The Cayley graph is
8-regular, not bipartite, and has girth exactly 13 (a tree to depth 6).

The vertices are the elements of PSL(2, 263): normalized matrices (first nonzero entry 1) of square
determinant, numbered in order of the code ((b q + c) q + d for (1, b, c, d); q^3 + c q + d for (0, 1, c, d)).
Prints the graph in sparse6, then the left multiplications by ((1, 1), (0, 1)) and ((0, 1), (-1, 0)), which
generate PSL(2, 263), so the checker searches from one vertex.
"""
import sys

import numpy as np

Q = 263
VERTICES = 9095592
CHUNK = 1 << 16
R = 153
ELEMENTS = [(4, 2, 0, -2, 0, -2, 0, -2),
            (4, 2, 0, -2, 0, -2, 0, 2),
            (4, 2, 0, -2, 0, 2, 0, -2),
            (4, 2, 0, -2, 0, 2, 0, 2),
            (4, 2, 0, 2, 0, -2, 0, -2),
            (4, 2, 0, 2, 0, -2, 0, 2),
            (4, 2, 0, 2, 0, 2, 0, -2),
            (4, 2, 0, 2, 0, 2, 0, 2)]
GENERATORS = [tuple((e[2 * t] + e[2 * t + 1] * R) % Q for t in range(4)) for e in ELEMENTS]


def main():
    q = Q
    inv = np.array([0] + [pow(t, -1, q) for t in range(1, q)], dtype=np.int64)
    square = np.zeros(q, dtype=bool)
    square[(np.arange(1, q) ** 2) % q] = True
    # Codes of all normalized matrices, and which are in PSL(2, q)
    size = q ** 3 + q * q
    member = np.zeros(size, dtype=bool)
    cc, dd = (t.ravel() for t in np.meshgrid(np.arange(q), np.arange(q), indexing="ij"))
    for b in range(q):
        det = (dd - b * cc) % q
        member[b * q * q:(b + 1) * q * q] = (det != 0) & square[det]
    det = (-cc) % q
    member[q ** 3:] = (det != 0) & square[det]
    elements = np.flatnonzero(member).astype(np.int64)
    rank = np.full(size, -1, dtype=np.int32)
    rank[elements] = np.arange(len(elements), dtype=np.int32)
    del member
    n = len(elements)
    assert n == VERTICES

    def decode(x):
        t = x < q ** 3
        return (np.where(t, 1, 0), np.where(t, x // (q * q), 1), np.where(t, (x // q) % q, (x - q ** 3) // q), x % q)

    def number(a, b, c, d):
        piv = np.where(a % q != 0, a, b) % q
        s = inv[piv]
        a, b, c, d = (a * s) % q, (b * s) % q, (c * s) % q, (d * s) % q
        r = rank[np.where(a == 1, (b * q + c) * q + d, q ** 3 + c * q + d)]
        assert np.all(r >= 0), "not in PSL(2, q)"
        return r

    u, v = next((u, v) for u in range(q) for v in range(q) if (u * u + v * v + 1) % q == 0)
    basis = [(1, 0, 0, 1), (0, q - 1, 1, 0), (u, v, v, (-u) % q)]
    I, J = basis[1], basis[2]
    K = ((I[0] * J[0] + I[1] * J[2]) % q, (I[0] * J[1] + I[1] * J[3]) % q,
         (I[2] * J[0] + I[3] * J[2]) % q, (I[2] * J[1] + I[3] * J[3]) % q)
    basis.append(K)
    mats = [tuple(sum(g[t] * basis[t][e] for t in range(4)) % q for e in range(4)) for g in GENERATORS]

    def right(x, s):
        a, b, c, d = decode(elements[x])
        e, f, g, h = s
        return number(a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

    def left(x, s):
        a, b, c, d = decode(elements[x])
        e, f, g, h = s
        return number(e * a + f * c, e * b + f * d, g * a + h * c, g * b + h * d)

    out = sys.stdout.buffer
    width = max(1, (n - 1).bit_length())
    head = bytearray(b":~~")
    head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    topbit = 1 << width
    shifts = np.arange(width, -1, -1, dtype=np.int64)
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.int64)
    carry = np.zeros(0, dtype=np.uint8)
    last = edges = 0
    for v0 in range(0, n, CHUNK):
        x = np.arange(v0, min(n, v0 + CHUNK), dtype=np.int64)
        nb = np.sort(np.stack([right(x, s) for s in mats], axis=1), axis=1)
        assert np.all(nb[:, 1:] != nb[:, :-1]) and np.all(nb != x[:, None]), "not a simple graph"
        lower = nb < x[:, None]
        has = lower.any(axis=1)
        vs, nb, lower = x[has], nb[has], lower[has]
        edges += int(lower.sum())
        if not len(vs):
            continue
        prev = np.concatenate([[last], vs[:-1]])
        jump = vs > prev + 1
        rec = np.full((len(vs), nb.shape[1] + 1), -1, dtype=np.int64)
        rec[jump, 0] = topbit | vs[jump]
        rec[:, 1:] = np.where(lower, nb, -1)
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
    assert 2 * edges == len(GENERATORS) * n
    for s in [(1, 1, 0, 1), (0, 1, q - 1, 0)]:
        for v0 in range(0, n, CHUNK):
            x = np.arange(v0, min(n, v0 + CHUNK), dtype=np.int64)
            out.write((b" " if v0 else b"") + " ".join(map(str, left(x, s).tolist())).encode())
        out.write(b"\n")
    out.flush()


if __name__ == "__main__":
    main()
