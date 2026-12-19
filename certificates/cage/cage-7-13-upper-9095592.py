"""A (7, 13)-graph on 9,095,592 vertices: the (8, 13) Cayley graph of PSL(2, 263) from the octahedral quaternion order
over Q(sqrt2), minus a perfect matching invariant under a Borel subgroup.

X is the Cayley graph of PSL(2, 263) (order 263 * (263^2 - 1) / 2 = 9095592) on the eight quaternions
(1 + sqrt2/2) + (sqrt2/2)(e1 i + e2 j + e3 k), e1, e2, e3 = +-1, of norm 3 + sqrt2 in the Z[sqrt2]-span of the
binary octahedral group (class number one), reduced modulo the prime (263, sqrt2 - 153) of Z[sqrt2], with
i -> ((0, -1), (1, 0)), j -> ((u, v), (v, -u)), u^2 + v^2 = -1, k = i j; X is 8-regular, not bipartite, of girth
13 (a tree to depth 6). The generators have odd order 33, so the usual matching rule (alternate edges of the cycles
of an even-order generator) does not apply; instead the matching is invariant under left multiplication by the
Borel subgroup B of upper triangular matrices of PSL(2, 263) (order 263 * 131), whose orbits on the vertices are
the 264 points [c : d] of the projective line (the bottom row of a matrix). Right multiplication by the generator
s_j sends the point [c : d] to [c : d] s_j. A perfect matching of the resulting graph on 264 points (its edges
x -- x s_j, found with a blossom algorithm) gives a label LABEL[x] in 0..7 for each point so that LABEL[x s_j] = 7 - j
when j = LABEL[x] (the generator s_{7-j} is the conjugate of s_j, hence its inverse in PGL). Deleting the edges
y -- y s_{LABEL[point(y)]} removes exactly one edge at every vertex, because the partner z = y s_j has label 7 - j
and z s_{7-j} = y; the graph is then 7-regular and, being a subgraph of X, has girth at least 13. A cycle of length
13 survives (the checker finds girth 13).

The vertices are the elements of PSL(2, 263): normalized matrices (first nonzero entry 1) of square
determinant, numbered in order of the code ((b q + c) q + d for (1, b, c, d); q^3 + c q + d for (0, 1, c, d)).
Prints the graph in sparse6, then the left multiplications by ((1, 1), (0, 1)) and ((w^2, 0), (0, 1)) for a
primitive root w, which generate B, so the checker searches from one vertex per B-orbit (264 of them).
"""
import sys

import numpy as np

Q = 263
VERTICES = 9095592
CHUNK = 1 << 16
LABEL = [5,0, 2, 7, 6, 6, 2, 7, 5, 5, 7, 7, 7, 5, 6, 6, 1, 6, 6, 5, 7, 7, 4, 0, 1, 6, 0, 1, 4, 0, 4, 6, 5, 4, 4, 1, 0, 6, 1, 6, 5, 1, 6, 1, 6, 3, 6, 5, 6, 4, 7, 0, 7, 4, 5, 2, 2, 7, 5, 0, 4, 6, 2, 6, 5, 3, 5, 7, 5, 5, 5, 4, 7, 7, 0, 4, 5, 1, 5, 2, 7, 6, 7, 3, 7, 2, 2, 0, 7, 7, 0, 7, 6, 7, 4, 3, 2, 4, 0, 1, 1, 1, 1, 0, 0, 6, 5, 7, 0, 1, 1, 5, 0, 2, 1, 0, 1, 4, 6, 2, 7, 3, 1, 5, 7, 6, 5, 4, 6, 7, 3, 2, 2, 2, 7, 0, 0, 6, 4, 5, 5, 1, 7, 0, 0, 7, 3, 6, 1, 1, 1, 0, 7, 3, 1, 1, 2, 4, 5, 7, 7, 0, 7, 2, 6, 3, 2, 5, 2, 0, 3, 1, 7, 4, 7, 1, 6, 0, 2, 3, 0, 2, 7, 6, 5, 0, 7, 2, 7, 4, 0, 6, 6, 0, 4, 4, 3, 6, 1, 2, 2, 6, 5, 4, 5, 2, 6, 2, 1, 0, 5, 0, 3, 0, 2, 3, 1, 3, 3, 2, 0, 5, 5, 6, 0, 4, 0, 3, 7, 0, 2, 2, 5, 1, 5, 3, 3, 1, 6, 2, 1, 0, 1, 6, 1, 3, 2, 1, 7, 2, 6, 3, 7, 1, 1, 3, 6, 2, 1, 0, 0, 1, 0, 6]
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

    label_arr = np.array(LABEL, dtype=np.int64)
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
        a, b, c, d = decode(elements[x])
        key = np.where(c != 0, (d * inv[c % q]) % q, q)
        lab = label_arr[key]
        drop = np.stack([right(x, s) for s in mats], axis=1)[np.arange(len(x)), lab]
        nb = nb[nb != drop[:, None]].reshape(len(x), len(mats) - 1)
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
    assert 2 * edges == (len(GENERATORS) - 1) * n
    w = next(t for t in range(2, q) if all(pow(t, (q - 1) // f, q) != 1 for f in (2, 131)))
    for s in [(1, 1, 0, 1), (w * w % q, 0, 0, 1)]:
        for v0 in range(0, n, CHUNK):
            x = np.arange(v0, min(n, v0 + CHUNK), dtype=np.int64)
            out.write((b" " if v0 else b"") + " ".join(map(str, left(x, s).tolist())).encode())
        out.write(b"\n")
    out.flush()


if __name__ == "__main__":
    main()
