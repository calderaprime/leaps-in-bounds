"""Class-cycle graphs on the part of the split Cayley hexagon H(q) opposite a flag
(agent hexodd, 2026-12-19).  Template: the constants block is filled in per certificate.

Coordinates (Van Maldeghem; De Kaey-Offer-Van Maldeghem, Innov. Incidence Geom. 4 (2006)
restricted to F_q): points (a,l,a1,l1,x), lines [k,b,k1,b1,y], all in F_q, incident iff
    x  = k a + b
    a1 = k a^2 + b1 + 2 a b
    l  = -k a^3 + y - 3 a^2 b - 3 a b1
    l1 = k^2 a^3 + k1 + 3 a b^2 + 3 k a^2 b - 3 a1 x - k l.
This is the incidence graph of H(q) restricted to the points opposite a point p and the
lines opposite a line L through p: q-regular, girth 12, 2q^5 vertices.  Each point lost
one line, [a,l,a1,l1]; the q points sharing it (all x) form a point class.  Each line lost
one point, (k,b,k1,b1); the q lines sharing it (all y) form a line class.

Kept: points with a not in DROP_A, lines with k not in DROP_K (each kept point then has
q - |DROP_K| lines, each kept line q - |DROP_A| points).  Added: a Hamiltonian cycle on
every point class and every line class:
  * class (a,l,a1,l1): the cycle a^-2 * SIGMA + f,  f = l/(3a^2) + a1/a  (q odd or even;
    in characteristic 2, 3 = 1);  i.e. x -> next element of that translated, scaled cycle;
  * class (k,b,k1,b1): the cycle TAU on y.
Degree q - |DROP| + 2.  The graph has girth 9 (see the certificate notes for the proof).

Output: sparse6 on the first line, then automorphisms (one per line), the images of the
vertices 0..n-1.  They are the coordinate maps T_l1(t), T_a1(t), T_a2(t) (root elations of
G_2(q) fixing the flag) for t in an F_p-basis of F_q, plus a torus element when DROP_A and
DROP_K are {0}.
"""
import sys
import numpy as np

# ---- constants (filled per certificate) ----
Q = 16
DROP_A = (0, 1)
DROP_K = (0, 1)
SIGMA = [0, 4, 6, 1, 13, 9, 15, 8, 10, 14, 12, 11, 7, 3, 5, 2]
TAU = [0, 11, 3, 12, 4, 7, 6, 13, 2, 1, 10, 9, 8, 5, 14, 15]
TORUS = False
# --------------------------------------------


def field_tables(order):
    prime, degree, low_terms = {
        5: (5, 1, 0), 7: (7, 1, 0), 8: (2, 3, 3), 9: (3, 2, 1), 11: (11, 1, 0),
        13: (13, 1, 0), 16: (2, 4, 3), 17: (17, 1, 0), 19: (19, 1, 0)}[order]
    digits = [[(x // prime**i) % prime for i in range(degree)] for x in range(order)]

    def encode(cs):
        return sum((c % prime) * prime**i for i, c in enumerate(cs))

    def multiply(left, right):
        cs = [0] * (2 * degree - 1)
        for i, x in enumerate(digits[left]):
            for j, y in enumerate(digits[right]):
                cs[i + j] += x * y
        for i in range(len(cs) - 1, degree - 1, -1):
            for j, c in enumerate(digits[low_terms]):
                cs[i - degree + j] -= cs[i] * c
        return encode(cs[:degree])
    add = np.array([[encode([u + v for u, v in zip(x, y)]) for y in digits] for x in digits], dtype=np.int64)
    mul = np.array([[multiply(x, y) for y in range(order)] for x in range(order)], dtype=np.int64)
    neg = np.array([list(row).index(0) for row in add], dtype=np.int64)
    inv = np.array([0] + [list(row).index(1) for row in mul[1:]], dtype=np.int64)
    return prime, add, mul, neg, inv


P, ADD, MUL, NEG, INV = field_tables(Q)


def A(*xs):
    r = xs[0]
    for x in xs[1:]:
        r = ADD[r, x]
    return r


def M(*xs):
    r = xs[0]
    for x in xs[1:]:
        r = MUL[r, x]
    return r


def S(x, y):
    return ADD[x, NEG[y]]


def C(m):
    """the integer m as a field element"""
    return int(m % P)


def C_(m, x):
    return MUL[C(m), x]


KEEP_A = [v for v in range(Q) if v not in DROP_A]
KEEP_K = [v for v in range(Q) if v not in DROP_K]
RANK_A = -np.ones(Q, dtype=np.int64)
RANK_A[KEEP_A] = np.arange(len(KEEP_A))
RANK_K = -np.ones(Q, dtype=np.int64)
RANK_K[KEEP_K] = np.arange(len(KEEP_K))
NPTS = len(KEEP_A) * Q**4
NLNS = len(KEEP_K) * Q**4
N = NPTS + NLNS


def point_coords():
    i = np.arange(NPTS, dtype=np.int64)
    a = np.array(KEEP_A, dtype=np.int64)[i // Q**4]
    return [a, (i // Q**3) % Q, (i // Q**2) % Q, (i // Q) % Q, i % Q]


def line_coords():
    i = np.arange(NLNS, dtype=np.int64)
    k = np.array(KEEP_K, dtype=np.int64)[i // Q**4]
    return [k, (i // Q**3) % Q, (i // Q**2) % Q, (i // Q) % Q, i % Q]


def pid(a, l, a1, l1, x):
    return (((RANK_A[a] * Q + l) * Q + a1) * Q + l1) * Q + x


def lid(k, b, k1, b1, y):
    return NPTS + (((RANK_K[k] * Q + b) * Q + k1) * Q + b1) * Q + y


def line_through(a, l, a1, l1, x, k):
    b = S(x, M(k, a))
    b1 = S(S(a1, M(k, a, a)), C_(2, M(a, b)))
    y = A(l, M(k, a, a, a), C_(3, M(a, a, b)), C_(3, M(a, b1)))
    k1 = A(S(A(l1, M(k, l)), A(M(k, k, a, a, a), C_(3, M(a, b, b)), C_(3, M(k, a, a, b)))), C_(3, M(a1, x)))
    return k, b, k1, b1, y


def edges():
    """all edges as one sorted int64 array of keys hi * N + lo"""
    keys = []
    a, l, a1, l1, x = point_coords()
    p = np.arange(NPTS, dtype=np.int64)
    for k in KEEP_K:
        L = lid(*line_through(a, l, a1, l1, x, np.full(NPTS, k, dtype=np.int64)))
        keys.append(L * N + p)
    # point class cycles: x = a^-2 * SIGMA[i] + f
    sig = np.array(SIGMA, dtype=np.int64)
    pos = np.zeros(Q, dtype=np.int64)
    pos[sig] = np.arange(Q)
    ainv = INV[a]
    ainv2 = M(ainv, ainv)
    if C(3) == 0:
        raise SystemExit("characteristic 3 is not handled by this template")
    f = A(M(l, INV[C(3)], ainv2), M(a1, ainv))
    i = pos[M(M(a, a), S(x, f))]
    nxt = A(M(ainv2, sig[(i + 1) % Q]), f)
    q2 = p - x + nxt
    lo, hi = np.minimum(p, q2), np.maximum(p, q2)
    keys.append(hi * N + lo)
    del a, l, a1, l1, x, ainv, ainv2, f, i, nxt, q2, lo, hi
    k, b, k1, b1, y = line_coords()
    w = NPTS + np.arange(NLNS, dtype=np.int64)
    tau = np.array(TAU, dtype=np.int64)
    tpos = np.zeros(Q, dtype=np.int64)
    tpos[tau] = np.arange(Q)
    w2 = w - y + tau[(tpos[y] + 1) % Q]
    lo, hi = np.minimum(w, w2), np.maximum(w, w2)
    keys.append(hi * N + lo)
    keys = np.concatenate(keys)
    keys.sort()
    return keys


def encode_sparse6(keys, out):
    n = N
    width = max(1, (n - 1).bit_length())
    buf = bytearray(b":")
    if n < 63:
        buf.append(63 + n)
    elif n < 258048:
        buf.append(126)
        buf.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        buf.extend((126, 126))
        buf.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    acc = size = last = 0
    top = 1 << width
    for start in range(0, len(keys), 1 << 20):
        chunk = keys[start:start + (1 << 20)]
        for v, u in zip((chunk // n).tolist(), (chunk % n).tolist()):
            if v > last + 1:
                acc = (acc << (width + 1)) | top | v
                size += width + 1
                last = v
            acc = (acc << (width + 1)) | ((top if v > last else 0) | u)
            size += width + 1
            last = v
            while size >= 6:
                size -= 6
                buf.append(63 + (acc >> size))
                acc &= (1 << size) - 1
        out.write(buf)
        buf = bytearray()
    if size:
        pad = 6 - size
        buf.append(63 + (acc << pad) + (1 << pad) - 1)
    buf.append(10)
    out.write(buf)


def perm(pmap, lmap):
    a, l, a1, l1, x = point_coords()
    img_p = pid(*pmap(a, l, a1, l1, x))
    k, b, k1, b1, y = line_coords()
    img_l = lid(*lmap(k, b, k1, b1, y))
    return np.concatenate([img_p, img_l])


def automorphisms():
    out = []
    t = 1
    basis = []
    while t < Q:
        basis.append(t)
        t *= P
    for t in basis:
        # T_l1(t): l1 + t ; k1 + t
        out.append(perm(lambda a, l, a1, l1, x: (a, l, a1, A(l1, t), x),
                        lambda k, b, k1, b1, y: (k, b, A(k1, t), b1, y)))
        # T_a1(t): (a, l - 3at, a1 + t, l1, x) ; [k, b, k1 + 3tb, b1 + t, y]
        out.append(perm(lambda a, l, a1, l1, x: (a, S(l, C_(3, M(a, t))), A(a1, t), l1, x),
                        lambda k, b, k1, b1, y: (k, b, A(k1, C_(3, M(t, b))), A(b1, t), y)))
        # T_a2(t): (a, l - 3a^2 t, a1 + 2at, l1 - 3a1 t - 3a t^2, x + t) ; [k, b + t, k1, b1, y]
        out.append(perm(lambda a, l, a1, l1, x: (a, S(l, C_(3, M(a, a, t))), A(a1, C_(2, M(a, t))),
                                                  S(l1, A(C_(3, M(a1, t)), C_(3, M(a, t, t)))), A(x, t)),
                        lambda k, b, k1, b1, y: (k, A(b, t), k1, b1, y)))
    if TORUS:
        # torus (lambda, kappa = lambda^-3): points (la, l, a1/l, l1/l^3, x/l^2), lines [k/l^3, b/l^2, k1/l^3, b1/l, y]
        g = next(v for v in range(2, Q) if len(set(_powers(v))) == Q - 1)
        li = INV[g]
        li2 = M(li, li)
        li3 = M(li2, li)
        out.append(perm(lambda a, l, a1, l1, x: (M(a, g), l, M(a1, li), M(l1, li3), M(x, li2)),
                        lambda k, b, k1, b1, y: (M(k, li3), M(b, li2), M(k1, li3), M(b1, li), y)))
    return out


def _powers(v):
    r, out = 1, []
    for _ in range(Q - 1):
        r = int(MUL[r, v])
        out.append(r)
    return out


def main():
    out = sys.stdout.buffer
    keys = edges()
    encode_sparse6(keys, out)
    del keys
    for g in automorphisms():
        line = " ".join(map(str, g.tolist())) + "\n"
        out.write(line.encode("ascii"))
    out.flush()


if __name__ == "__main__":
    main()
