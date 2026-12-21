#!/usr/bin/env python3
"""The arc-transitive coset graph gA -- g a t A of the group G = <a, t> of order 30720, given below as permutations of 197
points, where A = <a> is cyclic of order 4 and t is an involution.  Vertices: the 7680 left cosets gA; gA is joined to
g a^i t A (i = 0..3).  4-regular.  G acts by left multiplication, transitively on the vertices; the output is the sparse6 line
followed by the left multiplications by a and by t as vertex permutations (they generate G, so there is one vertex orbit)."""
import sys

import numpy as np

DEGREE = 197
ORDER = 30720
A = (
    1, 3, 2, 4, 0, 6, 8, 10, 11, 13, 14, 5, 16, 17, 19, 21, 22, 24, 26, 7, 28, 29, 31, 33, 9, 35, 36, 38, 39, 41,
    43, 12, 45, 46, 48, 49, 51, 53, 54, 56, 58, 15, 60, 61, 63, 64, 65, 67, 68, 70, 72, 18, 74, 75, 77, 79, 20, 80,
    81, 83, 84, 86, 88, 89, 91, 23, 94, 95, 97, 99, 25, 101, 102, 76, 104, 106, 108, 27, 110, 59, 112, 98, 114, 55,
    116, 118, 30, 103, 111, 120, 122, 32, 115, 124, 125, 127, 128, 34, 40, 129, 131, 105, 132, 130, 123, 133, 37,
    135, 136, 138, 139, 141, 142, 143, 100, 134, 42, 87, 146, 147, 44, 148, 149, 52, 151, 152, 154, 47, 155, 157,
    117, 82, 50, 71, 160, 150, 73, 162, 163, 164, 166, 62, 57, 153, 90, 168, 169, 171, 137, 144, 173, 174, 66, 176,
    177, 170, 179, 69, 181, 182, 92, 183, 121, 165, 78, 109, 172, 184, 175, 85, 96, 187, 186, 107, 93, 178, 113,
    189, 145, 190, 159, 191, 192, 167, 161, 156, 140, 119, 193, 126, 185, 195, 180, 196, 188, 158, 194,
)
T = (
    2, 3, 0, 1, 4, 7, 9, 5, 12, 6, 15, 11, 8, 18, 20, 10, 23, 25, 13, 27, 14, 30, 32, 16, 34, 17, 37, 19, 40, 42,
    21, 44, 22, 47, 24, 50, 52, 26, 55, 57, 28, 59, 29, 62, 31, 56, 66, 33, 69, 71, 35, 73, 36, 76, 78, 38, 45, 39,
    82, 41, 85, 87, 43, 90, 92, 93, 46, 96, 98, 48, 100, 49, 103, 51, 105, 107, 53, 109, 54, 111, 113, 81, 58, 115,
    117, 60, 97, 61, 119, 121, 63, 123, 64, 65, 126, 120, 67, 86, 68, 130, 70, 112, 133, 72, 134, 74, 106, 75, 137,
    77, 140, 79, 101, 80, 144, 83, 145, 84, 118, 88, 95, 89, 150, 91, 142, 153, 94, 131, 156, 158, 99, 127, 159,
    102, 104, 161, 149, 108, 160, 165, 110, 167, 124, 151, 114, 116, 170, 147, 172, 136, 122, 143, 175, 125, 178,
    174, 128, 180, 129, 132, 138, 135, 171, 163, 177, 139, 184, 141, 185, 186, 146, 162, 148, 188, 155, 152, 176,
    164, 154, 187, 157, 190, 182, 193, 166, 168, 169, 179, 173, 194, 181, 192, 191, 183, 189, 196, 195,
)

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


def main():
    gens = [np.array(A, dtype=np.uint8), np.array(T, dtype=np.uint8)]
    one = np.arange(DEGREE, dtype=np.uint8)
    elements = [one]
    index = {one.tobytes(): 0}
    right = [[], []]  # right[s][i] = number of elements[i] * gens[s]  (first the element, then the generator)
    for x in elements:  # the list grows while it is read: closure of <a, t>
        for s, gen in enumerate(gens):
            y = gen[x]
            key = y.tobytes()
            j = index.get(key)
            if j is None:
                j = index[key] = len(elements)
                elements.append(y)
            right[s].append(j)
    N = len(elements)
    assert N == ORDER
    table = np.array(elements)
    Ra, Rt = (np.array(r, dtype=np.int64) for r in right)
    g = np.arange(N, dtype=np.int64)
    orbit = [g]
    for _ in range(3):
        orbit.append(Ra[orbit[-1]])
    assert np.all(Ra[orbit[-1]] == g)
    rep = np.min(orbit, axis=0)
    reps = np.unique(rep)
    n = len(reps)
    assert n == ORDER // 4
    vertex = np.searchsorted(reps, rep)
    u, v = vertex, vertex[Rt]
    assert np.all(u != v), "loop"
    code = np.unique(np.minimum(u, v) * n + np.maximum(u, v))
    assert len(code) == 2 * n, "not 4-regular"
    lo, hi = code // n, code % n
    order = np.lexsort((lo, hi))
    lo, hi = lo[order], hi[order]
    out = sys.stdout.buffer
    out.write(encode_sparse6_edges(n, hi, lo))
    for gen in gens:  # left multiplication x -> gen * x
        left = np.array([index[table[i][gen].tobytes()] for i in reps], dtype=np.int64)
        img = vertex[left]
        assert len(np.unique(img)) == n
        out.write(" ".join(map(str, img.tolist())).encode() + b"\n")
    out.flush()


if __name__ == "__main__":
    main()
