#!/usr/bin/env python3
"""8-regular graph of girth 13 on 12649104 = |SL(2,233)| vertices: the Cayley graph of G = SL(2,233) with connection set {z, z^-1} U {x_i, x_i^-1 : i = 0,1,2}, where z = [[27,12],[72,196]], x_0 = [[178,189],[141,45]] and x_i = a^i x_0 a^-i for the GL(2,233) matrix a = [[82,99],[128,20]] of order 3 modulo scalars (a commutes with z). Conjugation by a is then an automorphism of the graph fixing the identity (vertex stabilizer of order 3), which divides the number of independent short-cycle conditions by 3; a random search of such a-invariant sets found this one. The registry checker searches from one vertex only, the output carrying two left-multiplication automorphisms that generate SL(2,233).

Generator template: a k-regular graph built from G = SL(2, P) as a 1- or 2-vertex voltage lift.

Vertices are (g, side), g in SL(2, P), side in {0, 1} (only side 0 when there are no bridges); the vertex number
is side * |G| + index(g).  The edges are
  loops at side s:  (g, s) ~ (g l, s)  for l in LOOPS_s  (each loop is one edge; g and g l^-1 are its two ends),
  bridges:          (g, 0) ~ (g b, 1)  for b in BRIDGES.
Left multiplication (g, s) -> (h g, s) is an automorphism for every h in G, so the graph has one orbit per side;
the output lists two such automorphisms (h = [[1,1],[0,1]] and [[0,-1],[1,0]], which generate SL(2, P)) after the
sparse6 line, as the cage checker expects (automorphisms: true).
"""
import sys
import numpy as np

P = 233
LOOPS0 = [(27, 12, 72, 196), (178, 189, 141, 45), (156, 74, 94, 67), (85, 191, 159, 138)]
LOOPS1 = []
BRIDGES = []

NG = P * (P * P - 1)
BIG = (P - 1) * P * P
TWO = len(BRIDGES) > 0
N = NG * (2 if TWO else 1)
INV = np.zeros(P, dtype=np.int64)
for _x in range(1, P):
    INV[_x] = pow(_x, P - 2, P)


def idx_of(a, b, c, d):
    r = ((a - 1) * P + b) * P + c
    r0 = BIG + (b - 1) * P + d
    return np.where(a > 0, r, r0)


def elem_of(idx):
    m = idx < BIG
    ia = np.where(m, idx, 0)
    a = ia // (P * P) + 1
    rem = ia % (P * P)
    b = rem // P
    c = rem % P
    d = ((1 + b * c) % P) * INV[a] % P
    j = np.where(m, 0, idx - BIG)
    b0 = j // P + 1
    d0 = j % P
    c0 = (-INV[b0]) % P
    return np.where(m, a, 0), np.where(m, b, b0), np.where(m, c, c0), np.where(m, d, d0)


def rmul(x, g):
    a, b, c, d = x
    ga, gb, gc, gd = g
    return ((a * ga + b * gc) % P, (a * gb + b * gd) % P, (c * ga + d * gc) % P, (c * gb + d * gd) % P)


def lmul(h, x):
    a, b, c, d = x
    ha, hb, hc, hd = h
    return ((ha * a + hb * c) % P, (ha * b + hb * d) % P, (hc * a + hd * c) % P, (hc * b + hd * d) % P)


def inverse(g):
    a, b, c, d = g
    return (d % P, (-b) % P, (-c) % P, a % P)


def darts(side):
    """(voltage, target side) for each dart leaving side `side`."""
    out = []
    loops = LOOPS0 if side == 0 else LOOPS1
    for l in loops:
        out.append((tuple(l), side))
        out.append((inverse(l), side))
    for b in BRIDGES:
        out.append((tuple(b) if side == 0 else inverse(b), 1 - side))
    return out


def size_chars(n):
    if n < 63:
        return [n + 63]
    if n < 258048:
        return [126, ((n >> 12) & 63) + 63, ((n >> 6) & 63) + 63, (n & 63) + 63]
    return [126, 126] + [((n >> s) & 63) + 63 for s in (30, 24, 18, 12, 6, 0)]


def main():
    out = sys.stdout.buffer
    k = (N - 1).bit_length()
    shifts = np.arange(k, -1, -1, dtype=np.int64)
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.int64)
    out.write(b':' + bytes(size_chars(N)))
    cur_v = 0
    left = np.zeros(0, dtype=np.int64)
    CH = 1 << 18
    for side in range(2 if TWO else 1):
        dl = darts(side)
        for lo in range(0, NG, CH):
            hi = min(NG, lo + CH)
            x = elem_of(np.arange(lo, hi, dtype=np.int64))
            nb = np.stack([tgt * NG + idx_of(*rmul(x, g)) for g, tgt in dl], axis=1)
            v = side * NG + np.arange(lo, hi, dtype=np.int64)
            rows, cols = np.nonzero(nb < v[:, None])
            ev = v[rows]
            eu = nb[rows, cols]
            if len(ev) == 0:
                continue
            prev = np.concatenate([[cur_v], ev[:-1]])
            same = ev == prev
            nxt = ev == prev + 1
            jump = ~(same | nxt)
            cnt = 1 + jump.astype(np.int64)
            start = np.cumsum(cnt) - cnt
            vals = np.zeros(int(cnt.sum()), dtype=np.int64)
            vals[start + cnt - 1] = (nxt.astype(np.int64) << k) | eu
            vals[start[jump]] = (1 << k) | ev[jump]
            cur_v = int(ev[-1])
            vals = np.concatenate([left, vals])
            m = len(vals) // 6 * 6
            left = vals[m:]
            vals = vals[:m]
            if m:
                bits = ((vals[:, None] >> shifts[None, :]) & 1).astype(np.uint8)
                chars = bits.reshape(-1, 6) @ weights + 63
                out.write(chars.astype(np.uint8).tobytes())
    if len(left):
        bits = ((left[:, None] >> shifts[None, :]) & 1).reshape(-1)
        pad = (-len(bits)) % 6
        bits = np.concatenate([bits, np.ones(pad, dtype=np.int64)])
        out.write((bits.reshape(-1, 6) @ weights + 63).astype(np.uint8).tobytes())
    out.write(b'\n')
    # automorphisms: left multiplication by h, on both sides
    for h in ((1, 1, 0, 1), (0, P - 1, 1, 0)):
        first = True
        for side in range(2 if TWO else 1):
            for lo in range(0, NG, CH):
                hi = min(NG, lo + CH)
                x = elem_of(np.arange(lo, hi, dtype=np.int64))
                img = side * NG + idx_of(*lmul(h, x))
                s = ' '.join(map(str, img.tolist())).encode()
                out.write(s if first else b' ' + s)
                first = False
        out.write(b'\n')


if __name__ == '__main__':
    main()
