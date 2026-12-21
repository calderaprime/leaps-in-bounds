#!/usr/bin/env python3
"""Coset graph Cos(G; A, B), G = A6 x (C11^2 : C5), order 217800, as a direct product of permutation groups.
FACTORS lists, for each factor, its order and the components (images of 0..d-1) of the generators a and b.  A = <a>, B = <b> are cyclic
of order 5.  Vertices: left cosets gA and gB; each g in G is an edge joining gA to gB.  5-regular, bipartite, on 2|G|/5 = 87120
vertices.  G acts by left multiplication; the output is the sparse6 line followed by the left multiplications by a and b as vertex
permutations (a and b generate G, so there are two vertex orbits)."""
import sys

import numpy as np

K = 5
FACTORS = [  # (order, component of a, component of b)
    (360, (0, 2, 3, 4, 5, 1),
     (5, 4, 2, 1, 0, 3)),
    (605, (0, 3, 6, 9, 1, 4, 7, 10, 2, 5, 8, 11, 16, 21, 15, 20, 14, 19, 13, 18, 12, 17),
     (1, 4, 7, 10, 2, 5, 8, 0, 3, 6, 9, 20, 14, 19, 13, 18, 12, 17, 11, 16, 21, 15)),
]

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


def closure(order, a, b):
    """Elements of <a, b> (products apply the left factor first) and the tables g -> ga, gb, ag, bg."""
    one = tuple(range(len(a)))
    els, idx = [one], {one: 0}
    for x in els:
        for s in (a, b):
            y = tuple(s[i] for i in x)
            if y not in idx:
                idx[y] = len(els)
                els.append(y)
    assert len(els) == order
    right = [np.array([idx[tuple(s[i] for i in x)] for x in els], dtype=np.int64) for s in (a, b)]
    left = [np.array([idx[tuple(x[i] for i in s)] for x in els], dtype=np.int64) for s in (a, b)]
    return right + left


def main():
    size = 1
    for order, _, _ in FACTORS:
        size *= order
    g = np.arange(size, dtype=np.int64)
    tables = [np.zeros(size, dtype=np.int64) for _ in range(4)]  # right a, right b, left a, left b on G in mixed radix
    weight = 1
    for order, a, b in FACTORS:
        digit = g // weight % order
        for t, f in zip(tables, closure(order, a, b)):
            t += f[digit] * weight
        weight *= order
    right_a, right_b, left_a, left_b = tables

    def cosets(r):
        x, rep = g, g
        for _ in range(K - 1):
            x = r[x]
            rep = np.minimum(rep, x)
        assert np.array_equal(r[x], g)
        reps = np.unique(rep)
        assert len(reps) == size // K
        return np.searchsorted(reps, rep), reps

    id_a, rep_a = cosets(right_a)
    id_b, rep_b = cosets(right_b)
    half = len(rep_a)
    n = 2 * half
    lo, hi = id_a, half + id_b
    order = np.lexsort((lo, hi))
    lo, hi = lo[order], hi[order]
    assert np.all(np.diff(hi * n + lo) > 0), "multiple edge"
    out = sys.stdout.buffer
    out.write(encode_sparse6_edges(n, hi, lo))
    for left in (left_a, left_b):
        image = np.concatenate([id_a[left[rep_a]], half + id_b[left[rep_b]]])
        assert len(np.unique(image)) == n
        out.write(" ".join(map(str, image.tolist())).encode() + b"\n")
    out.flush()


if __name__ == "__main__":
    main()