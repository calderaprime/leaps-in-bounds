"""Sparse6 generator: a route-chart (affine line) lift over F_3^5 of a voltage graph with 2 base vertices and 6 darts each over Z_55 x| Z_10, with one edge inside every fibre."""
import sys
import numpy as np

q, k, m, n, r, blocks = 3, 5, 55, 10, 9, 2
# darts: tail block, head block, group element (x, j), direction v, matrix M (rows); (u, h, y) ~ (w, h g, M y + t v) for t in F_3
DARTS = [
    (0, 1, (25, 7), [1, 0, 2, 2, 2], [[0, 0, 1, 1, 2], [1, 1, 0, 2, 1], [0, 0, 2, 1, 2], [1, 2, 0, 0, 0], [0, 1, 1, 1, 0]]),
    (0, 0, (11, 9), [0, 0, 0, 1, 1], [[2, 1, 2, 0, 0], [0, 1, 1, 2, 0], [2, 2, 0, 0, 2], [0, 2, 1, 0, 1], [0, 2, 1, 1, 2]]),
    (0, 1, (5, 0), [0, 2, 2, 0, 2], [[2, 1, 1, 2, 2], [2, 1, 2, 0, 1], [0, 1, 0, 0, 0], [1, 0, 2, 2, 1], [2, 1, 2, 2, 0]]),
    (0, 1, (6, 3), [2, 0, 2, 2, 0], [[0, 0, 2, 0, 2], [2, 2, 1, 2, 0], [0, 1, 2, 1, 0], [1, 1, 0, 1, 2], [0, 0, 1, 1, 2]]),
    (0, 0, (11, 1), [2, 1, 2, 0, 0], [[1, 2, 1, 0, 2], [0, 2, 0, 2, 2], [1, 0, 2, 2, 0], [1, 1, 2, 1, 2], [2, 2, 1, 1, 2]]),
    (0, 1, (47, 4), [0, 1, 0, 2, 1], [[2, 1, 1, 2, 2], [2, 1, 2, 2, 2], [2, 2, 2, 0, 2], [0, 1, 1, 1, 1], [1, 1, 2, 1, 2]]),
    (1, 1, (24, 2), [0, 1, 2, 1, 2], [[0, 1, 2, 1, 2], [1, 2, 0, 0, 1], [2, 1, 0, 2, 0], [1, 2, 1, 0, 0], [1, 0, 0, 0, 2]]),
    (1, 0, (28, 6), [2, 1, 1, 1, 2], [[0, 2, 1, 1, 1], [0, 0, 2, 1, 2], [2, 1, 0, 0, 0], [0, 2, 2, 2, 1], [1, 0, 2, 1, 0]]),
    (1, 0, (35, 3), [1, 2, 1, 2, 2], [[1, 2, 1, 2, 0], [1, 2, 1, 1, 0], [2, 0, 1, 0, 0], [0, 1, 1, 2, 1], [1, 1, 2, 2, 1]]),
    (1, 0, (31, 7), [1, 1, 0, 1, 1], [[0, 2, 2, 0, 0], [1, 0, 1, 0, 2], [1, 2, 0, 2, 0], [0, 2, 0, 2, 1], [1, 1, 0, 1, 0]]),
    (1, 0, (50, 0), [2, 2, 0, 1, 2], [[2, 1, 0, 1, 0], [0, 0, 1, 0, 0], [0, 2, 2, 1, 2], [1, 0, 2, 1, 0], [2, 1, 1, 2, 2]]),
    (1, 1, (16, 8), [1, 2, 2, 2, 2], [[1, 1, 1, 1, 0], [2, 1, 2, 2, 2], [1, 0, 1, 2, 2], [1, 0, 0, 1, 2], [1, 1, 1, 1, 2]]),
]
# fibre edges: (u, h, y) ~ (u, h, -y + w_u)
FIBRE = [[0, 0, 2, 1, 2], [1, 0, 0, 1, 1]]
H, Q = m * n, q ** k
Y = np.array([[y // q ** i % q for i in range(k)] for y in range(Q)])
W = q ** np.arange(k)
X, J = np.arange(H) // n, np.arange(H) % n
P = np.array([pow(r, j, m) for j in range(n)])
rows, cols = [], []


def join(u, w, head, img):                                             # (u, h, y) ~ (w, head[h], img[y])
    rows.append((u * H * Q + np.arange(H * Q)))
    cols.append((w * H * Q + head[:, None] * Q + (img % q @ W)[None, :]).ravel())


for u, w, (gx, gj), v, M in DARTS:
    for t in range(q):
        join(u, w, (X + P[J] * gx) % m * n + (J + gj) % n, Y @ np.array(M).T + t * np.array(v))
for u, w in enumerate(FIBRE):
    join(u, u, np.arange(H), np.array(w) - Y)
a, b = np.concatenate(rows), np.concatenate(cols)
a, b = a[a != b], b[a != b]                                            # fixed points carry no loop
N = blocks * H * Q
e = np.unique(np.maximum(a, b) * N + np.minimum(a, b))
hi, lo = e // N, e % N
assert (hi > lo).all()


def sparse6(N, hi, lo):
    w = int(N - 1).bit_length()
    prev = np.concatenate([[0], hi[:-1]])
    jump = hi > prev + 1                                              # an extra unit (1, hi) sets the current vertex
    pos = np.arange(len(hi)) + np.cumsum(jump)
    unit = np.zeros(len(hi) + int(jump.sum()), dtype=np.int64)
    unit[pos] = lo + ((hi == prev + 1).astype(np.int64) << w)
    unit[pos[jump] - 1] = hi[jump] + (1 << w)
    bits = ((unit[:, None] >> np.arange(w, -1, -1)) & 1).astype(np.uint8).ravel()
    pad = -len(bits) % 6
    if pad:
        bits = np.concatenate([bits, np.ones(pad, dtype=np.uint8)])
    body = (bits.reshape(-1, 6) @ np.array([32, 16, 8, 4, 2, 1]) + 63).astype(np.uint8).tobytes()
    size = [63, N >> 12 & 63, N >> 6 & 63, N & 63] if N < 258048 else [63, 63] + [N >> i & 63 for i in range(30, -1, -6)]
    return b":" + bytes(x + 63 for x in size) + body + b"\n"


sys.stdout.buffer.write(sparse6(N, hi, lo))
for x, j in ((1, 0), (0, 1)):                                         # left multiplication by two generators of the group
    left = (x + P[j] * X) % m * n + (J + j) % n
    p = (np.arange(blocks)[:, None, None] * H * Q + left[None, :, None] * Q + np.arange(Q)[None, None, :]).ravel()
    sys.stdout.write(" ".join(map(str, p.tolist())) + "\n")
    sys.stdout.flush()
