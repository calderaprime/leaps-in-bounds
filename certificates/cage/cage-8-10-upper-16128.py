#!/usr/bin/env python3
"""An 8-regular graph of girth 10 on 16128 vertices: a Cayley graph of H = (C2^6 : C9) x (C7 : C4).

H = (F64 : <x>) x (C7 : C4) with F64 = F2[x]/(x^6 + x^3 + 1); x has order 9 and acts on F64 by multiplication, and the
generator of C4 inverts C7.  S consists of the four elements in CONNECT and their inverses.
Vertices: the elements of H.  Edges: {h, s h} for s in S.
Automorphisms: the maps h -> h s for s in S (right multiplication), which act transitively on the vertices.
Output: the sparse6 line, then these eight automorphisms as vertex permutations."""
import sys

import numpy as np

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


# H = (F64 : C9) x (C7 : C4).  F64 = F2[x]/(x^6 + x^3 + 1), where x has order 9.  An element (v, m, i, e), with v in F64
# (six bits), m mod 9, i mod 7 and e mod 4, is number v + 64 (m + 9 (i + 7 e)).  The product is
# (v, m, i, e) (w, n, j, f) = (v + x^m w, m + n, i + (-1)^e j, e + f).
N = 64 * 9 * 7 * 4
CONNECT = ((15, 6, 0, 1), (14, 5, 1, 1), (43, 1, 2, 1), (58, 7, 4, 1))      # the connection set is these and their inverses

XPOW = np.zeros((9, 64), dtype=np.int64)          # XPOW[m, v] = x^m v
XPOW[0] = np.arange(64)
for m in range(1, 9):
    XPOW[m] = XPOW[m - 1] << 1
    XPOW[m] ^= (XPOW[m] >> 6) * 0b1001001


def times(g, h):
    """Product in H; g and h are (v, m, i, e), integers or arrays."""
    return (g[0] ^ XPOW[g[1], h[0]], (g[1] + h[1]) % 9, (g[2] + (1 - 2 * (g[3] % 2)) * h[2]) % 7, (g[3] + h[3]) % 4)


def number(h):
    return h[0] + 64 * (h[1] + 9 * (h[2] + 7 * h[3]))


def inverse(g):
    v, m, i, e = g
    return (int(XPOW[-m % 9, v]), -m % 9, (2 * (e % 2) - 1) * i % 7, -e % 4)


def cayley_graph():
    """elements (arrays v, m, i, e in the order of their numbers), the connection set, and table[k, h] = number of s_k h."""
    index = np.arange(N)
    elements = (index % 64, index // 64 % 9, index // 576 % 7, index // 4032)
    connect = list(CONNECT) + [inverse(s) for s in CONNECT]
    assert all(number(times(s, inverse(s))) == 0 for s in connect) and len(set(connect)) == 8
    table = np.array([number(times(s, elements)) for s in connect])
    return elements, connect, table


def main():
    elements, connect, table = cayley_graph()
    u = np.tile(np.arange(N, dtype=np.int64), 8)
    v = table.ravel()
    assert np.all(u != v), "loop"
    code = np.unique(np.minimum(u, v) * N + np.maximum(u, v))
    assert len(code) == 4 * N, "not 8-regular"
    lo, hi = code // N, code % N
    order = np.lexsort((lo, hi))
    out = sys.stdout.buffer
    out.write(encode_sparse6_edges(N, hi[order], lo[order]))
    for s in connect:                              # right multiplication h -> h s
        image = number(times(elements, s))
        assert len(np.unique(image)) == N
        out.write(" ".join(map(str, image.tolist())).encode() + b"\n")
    out.flush()


if __name__ == "__main__":
    main()
