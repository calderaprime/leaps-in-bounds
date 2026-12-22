#!/usr/bin/env python3
"""An 11-regular graph of girth 10 on 190080 vertices: the Cayley graph of the Mathieu group M12:2 on eleven involutions.

The group T = <v, t> acts on 24 points, the pairs (side, z) with side 0 or 1 and z in {0, 1, ..., 10, inf} = the projective
line over F11.  The permutation v is z -> z + 1 on both sides (inf is fixed), and t is the involution that joins (0, z) to
(1, F(z)), where F(0) = inf, F(inf) = 0 and, for z = 1, ..., 10, F(z) = 3z if z is a square modulo 11 and F(z) = 4z if
it is not.  T is M12:2 of order 190080: M12 (order 95040) acts on each of the two 12-point sets (the two actions are
interchanged by an outer automorphism), and t lies outside M12.  The connection set is S = {s_i = v^i t v^-i : i = 0..10},
eleven outer involutions, s_i (0, z) = (1, i + F(z - i)): the conjugates of t under the cyclic group <v> of order 11.

Vertices: the elements of T, numbered in the order in which a breadth-first search from the identity meets them, multiplying
on the right by the s_i (products are read from left to right: x * s means x first, then s).  Edges: {x, x * s_i}.
The graph is 11-regular and bipartite (all s_i lie outside M12), with the cosets M12 and T - M12 as its two sides.
Automorphisms: the left multiplications x -> v * x and x -> t * x; they generate T, which acts regularly on the vertices.
Output: the sparse6 line, then these two permutations."""
import sys

import numpy as np

SQUARES = {1, 3, 4, 5, 9}                 # the nonzero squares modulo 11
ORDER = 190080
INF = 11


def encode_sparse6_edges(n, hi, lo):
    width = max(1, (n - 1).bit_length())
    out = bytearray(b":")
    if n < 63:
        out.append(63 + n)
    elif n < 258048:
        out.append(126)
        out.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        out.extend((126, 126))
        out.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    buf = size = last = 0
    top = 1 << width
    for v, u in zip(hi.tolist(), lo.tolist()):
        if v > last + 1:
            buf = (buf << (width + 1)) | top | v
            size += width + 1
            last = v
        buf = (buf << (width + 1)) | ((top if v > last else 0) | u)
        size += width + 1
        last = v
        while size >= 6:
            size -= 6
            out.append(63 + (buf >> size))
            buf &= (1 << size) - 1
    if size:
        pad = 6 - size
        out.append(63 + (buf << pad) + (1 << pad) - 1)
    out.append(10)
    return bytes(out)


def points():
    """The permutations v and t of the 24 points (side, z) = 12 * side + z, z = 11 standing for inf."""
    def F(z):
        if z == 0:
            return INF
        if z == INF:
            return 0
        return 3 * z % 11 if z in SQUARES else 4 * z % 11

    v = np.zeros(24, dtype=np.uint8)
    t = np.zeros(24, dtype=np.uint8)
    for z in range(12):
        for side in (0, 1):
            v[12 * side + z] = 12 * side + ((z + 1) % 11 if z != INF else INF)
        t[z] = 12 + F(z)                       # t joins (0, z) and (1, F(z))
        t[12 + F(z)] = z
    return v, t


def main():
    v, t = points()
    one = np.arange(24, dtype=np.uint8)
    assert np.array_equal(t[t], one)
    power = [one]
    for _ in range(10):
        power.append(v[power[-1]])
    assert np.array_equal(v[power[-1]], one)
    # s_i = v^i t v^-i, the permutation (first v^-i, then t, then v^i)
    S = [power[i][t[power[(11 - i) % 11]]] for i in range(11)]
    assert all(np.array_equal(s[s], one) for s in S) and len({s.tobytes() for s in S}) == 11

    elements = [one]
    index = {one.tobytes(): 0}
    table = [[] for _ in S]                   # table[k][i] = number of elements[i] * S[k]
    for x in elements:                        # the list grows while it is read: closure of <S>
        for k, s in enumerate(S):
            y = s[x]
            key = y.tobytes()
            j = index.get(key)
            if j is None:
                j = index[key] = len(elements)
                elements.append(y)
            table[k].append(j)
    n = len(elements)
    assert n == ORDER
    u = np.tile(np.arange(n, dtype=np.int64), 11)
    w = np.array(table, dtype=np.int64).ravel()
    assert np.all(u != w), "loop"
    code = np.unique(np.minimum(u, w) * n + np.maximum(u, w))
    assert len(code) == 11 * n // 2, "not 11-regular"
    lo, hi = code // n, code % n
    order = np.lexsort((lo, hi))
    out = sys.stdout.buffer
    out.write(encode_sparse6_edges(n, hi[order], lo[order]))
    stack = np.array(elements)
    for g in (v, t):                          # left multiplication x -> g * x
        image = np.array([index[row.tobytes()] for row in stack[:, g]], dtype=np.int64)
        assert len(np.unique(image)) == n
        out.write(" ".join(map(str, image.tolist())).encode() + b"\n")
    out.flush()


if __name__ == "__main__":
    main()
