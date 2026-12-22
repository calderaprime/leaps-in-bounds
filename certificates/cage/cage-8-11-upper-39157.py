"""A 8-regular graph of girth 11 on 39,157 vertices, by excision from the incidence graph of the split Cayley hexagon
H(7) (8-regular, girth 12, 39,216 vertices), which this program builds itself.

H(7) here: its points are the points of the quadric a^2+be+cf+dg = 0 in PG(6,7), its lines the lines of the quadric
whose Grassmann coordinates satisfy the usual linear equations.  Vertices 0..m-1 are the points, m..2m-1 the lines.

REMOVED lists 59 lines of H(7) that are pairwise opposite (at distance 6 in the incidence graph).  They are deleted,
and the 8 points of each of them are joined in pairs by the new edges NEW.  Every such point loses one neighbour and
gets one, so the graph stays 8-regular.

Why the girth is at least 11.  A cycle without new edges lies in H(7), so has length at least 12.  The two ends of a
new edge are points of one deleted line, so every other path between them in H(7) minus that line has length at least
10: a cycle with one new edge has length at least 11.  Take two new edges x1y1 and x2y2 on two different deleted lines.
Every point of one line has exactly one point of the other at distance 4 (its projection) and is at distance 6 from the
rest, so a cycle through both edges has length at least 2 + 4 + 4 = 10, and it is 10 only if x1y1 and x2y2 are
projections of each other.  NEW is chosen so that this never happens.  Two edges on the same deleted line, or three or
more new edges, give longer cycles.  (The exact girth 11 is checked on the output.)

Output: the graph in sparse6."""
import sys
import numpy as np

Q = 7
# GF(Q) = GF(P)[t]/(reduction): t^DEG = the element LOW, elements are integers written in base P
P, DEG, LOW = (7, 1, 0)

# the deleted lines (vertex numbers) and the new edges (pairs of points)
REMOVED = [19623, 20004, 20052, 20419, 20443, 20790, 21213, 21610, 21986, 21994, 22003, 22698, 22999, 23010, 23042, 23386, 24059, 24373, 25423, 25793, 26821, 27162, 27497, 27817, 27847, 28156, 28180, 28515, 28537, 28845, 28859, 29187, 29214, 29230, 29537, 29547, 29894, 30235, 30571, 30925, 30941, 31277, 31606, 31615, 31957, 32294, 32651, 32674, 32974, 32993, 33328, 33353, 33678, 34008, 34388, 35064, 35412, 39160, 39200]
NEW = [(1, 10813), (49, 7965), (55, 7024), (101, 13122), (104, 9928), (147, 18480), (200, 5306), (250, 8451), (297, 8357), (298, 12242), (300, 6929), (398, 7768), (441, 13511), (443, 15336), (447, 16817), (496, 5404), (592, 13706), (637, 12974), (786, 9681), (839, 3979), (986, 19068), (1034, 18579), (1082, 12824), (1127, 8010), (1132, 11497), (1176, 12193), (1179, 17308), (1227, 8501), (1230, 6581), (1274, 9531), (1276, 15480), (1323, 11009), (1327, 18235), (1329, 14201), (1372, 18826), (1373, 12144), (1423, 9635), (1472, 13025), (1520, 11643), (1570, 6879), (1573, 15918), (1621, 10465), (1667, 13073), (1669, 2853), (1717, 7278), (1765, 13563), (1816, 9829), (1819, 12040), (1862, 3588), (1865, 6388), (1913, 2506), (1916, 18926), (1963, 8743), (2010, 2654), (2063, 15383), (2160, 10663), (2209, 6291), (2413, 19071), (2414, 13271), (2460, 6043), (2508, 11696), (2605, 6144), (2610, 7717), (2653, 5211), (2751, 14198), (2755, 10956), (2756, 8061), (2805, 14649), (2850, 10220), (2854, 6582), (2855, 16412), (2900, 14843), (2902, 8748), (2950, 12437), (2999, 10616), (3047, 9287), (3051, 7023), (3097, 8498), (3243, 6389), (3244, 8109), (3292, 15871), (3390, 5704), (3438, 16169), (3488, 11397), (3491, 7817), (3535, 10809), (3536, 12337), (3538, 7324), (3541, 18236), (3585, 17016), (3732, 16604), (3734, 16868), (3736, 12385), (3780, 15089), (3782, 14344), (3786, 11843), (3834, 6340), (3929, 8156), (4031, 9880), (4074, 12582), (4128, 5405), (4129, 9386), (4221, 12781), (4224, 11107), (4274, 15284), (4422, 8453), (4423, 6779), (4518, 7911), (4568, 7620), (4871, 17843), (4920, 17455), (5012, 8547), (5065, 15971), (5259, 13904), (5307, 9434), (5309, 16816), (5356, 8058), (5360, 9929), (5407, 15183), (5459, 17653), (5504, 9636), (5505, 15235), (5507, 8844), (5557, 16071), (5603, 17212), (5654, 16364), (5850, 17015), (5894, 13171), (5895, 10224), (5993, 11839), (6046, 16558), (6189, 16753), (6238, 8749), (6337, 16408), (6339, 18040), (6386, 15580), (6437, 7277), (6635, 16608), (6683, 11695), (6731, 12483), (6777, 14650), (6781, 17112), (6826, 14895), (6927, 17794), (7022, 16313), (7070, 12190), (7119, 13809), (7120, 9090), (7226, 11937), (7274, 17994), (7472, 17358), (7521, 10662), (7522, 16818), (7570, 14103), (7616, 16508), (7666, 16310), (7719, 13565), (7813, 12383), (7916, 14648), (8063, 12042), (8111, 17845), (8112, 16114), (8160, 13172), (8209, 10862), (8258, 15036), (8500, 18974), (8550, 10369), (8747, 16708), (8796, 14840), (8846, 16021), (8894, 18289), (9043, 18872), (9283, 14894), (9332, 9882), (9435, 17211), (9528, 16215), (9637, 18921), (9779, 18633), (9830, 18433), (9881, 15232), (9926, 18875), (9976, 14891), (10026, 13905), (10123, 15433), (10172, 17650), (10370, 16961), (10373, 14448), (10419, 15532), (10421, 17457), (10467, 18484), (10518, 17255), (10760, 13462), (10814, 18186), (10861, 14102), (10911, 15086), (11053, 13021), (11153, 12879), (11157, 15385), (11253, 13414), (11304, 18286), (11499, 17746), (11592, 15824), (11739, 18385), (11838, 12438), (12336, 14795), (12435, 15874), (12584, 15530), (12630, 15380), (12830, 19118), (12928, 16414), (12977, 18238), (13020, 18042), (13069, 17503), (13124, 15431), (13314, 18435), (13465, 18336), (13515, 16863), (13564, 17258), (13710, 17947), (13804, 16659), (14197, 14893), (14294, 15233), (14348, 19070), (14548, 17504), (14598, 18482), (15285, 17941), (15428, 17701), (16164, 17402), (19208, 19213), (19209, 19211), (19210, 19214), (19212, 19606), (19453, 19456), (19454, 19457), (19455, 19601), (19458, 19459)]
# generators of a group of automorphisms: 7x7 matrices acting on the coordinates (may be empty)
AUTOMORPHISMS = []


def field():
    dig = [[(x // P**i) % P for i in range(DEG)] for x in range(Q)]
    enc = lambda cs: sum((c % P) * P**i for i, c in enumerate(cs))

    def mult(a, b):
        co = [0] * (2 * DEG - 1)
        for i, x in enumerate(dig[a]):
            for j, y in enumerate(dig[b]):
                co[i + j] += x * y
        for i in range(len(co) - 1, DEG - 1, -1):
            for j, c in enumerate(dig[LOW]):
                co[i - DEG + j] -= co[i] * c
        return enc(co[:DEG])

    add = np.array([[enc([u + v for u, v in zip(x, y)]) for y in dig] for x in dig], dtype=np.uint8)
    mul = np.array([[mult(x, y) for y in range(Q)] for x in range(Q)], dtype=np.uint8)
    neg = np.array([int(np.nonzero(add[x] == 0)[0][0]) for x in range(Q)], dtype=np.uint8)
    inv = np.array([0] + [int(np.nonzero(mul[x] == 1)[0][0]) for x in range(1, Q)], dtype=np.uint8)
    return add, mul, neg, inv


ADD, MUL, NEG, INV = field()


def normalize(V):
    lead = V[np.arange(len(V)), np.argmax(V != 0, axis=1)]
    return MUL[INV[lead][:, None], V]


def key(V):
    pv = np.argmax(V != 0, axis=1)
    k = np.zeros(len(V), dtype=np.int64)
    for i in range(1, 7):
        k = k * Q + np.where(i > pv, V[:, i], 0)
    return k + pv.astype(np.int64) * Q**6


def on_quadric(V):
    a, b, c, d, e, f, g = V.T
    return ADD[ADD[MUL[a, a], MUL[b, e]], ADD[MUL[c, f], MUL[d, g]]] == 0


def build_points():
    out = []
    for pv in range(7):
        free = 6 - pv
        head = min(2, free)
        rest = free - head
        tail = np.indices((Q,) * rest, dtype=np.uint8).reshape(rest, -1).T if rest else np.zeros((1, 0), np.uint8)
        for h in range(Q**head):
            block = np.zeros((len(tail), 7), dtype=np.uint8)
            block[:, pv] = 1
            x = h
            for i in range(head - 1, -1, -1):
                block[:, pv + 1 + i] = x % Q
                x //= Q
            if rest:
                block[:, pv + 1 + head:] = tail
            block = block[on_quadric(block)]
            if len(block):
                out.append(block)
    return np.concatenate(out)


def directions(points):
    """the Q+1 other-point directions of the lines on each of the given points"""
    n = len(points)
    a, b, c, d, e, f, g = points.T
    A, B, C, D, E, F, G = NEG[points].T
    z = np.zeros(n, dtype=np.uint8)
    unit = np.zeros((n, 7), dtype=np.uint8)
    unit[np.arange(n), np.argmax(points == 1, axis=1)] = 1
    rows = [[a, z, z, z, b, c, d], [B, a, z, z, z, g, F], [C, z, a, z, G, z, e], [D, z, z, a, f, E, z],
            [e, z, D, c, A, z, z], [f, d, z, B, z, A, z], [g, C, b, z, z, z, A], [a, e, f, g, z, z, z]]
    R = np.stack([np.stack(r, axis=1) for r in rows] + [unit], axis=1).copy()
    h = np.zeros(n, dtype=np.int64)
    pivot = np.full((n, 7), -1, dtype=np.int64)
    idx = np.arange(n)
    for j in range(7):
        cand = (R[:, :, j] != 0) & (np.arange(9)[None, :] >= h[:, None])
        w = idx[cand.any(axis=1)]
        if not len(w):
            continue
        src = np.argmax(cand[w], axis=1)
        hw = h[w]
        row = R[w, src].copy()
        R[w, src] = R[w, hw]
        row = MUL[INV[row[:, j]][:, None], row]
        R[w, hw] = row
        fac = NEG[R[w, :, j]]
        fac[np.arange(len(w)), hw] = 0
        R[w] = ADD[R[w], MUL[fac[:, :, None], row[:, None, :]]]
        pivot[w, j] = hw
        h[w] += 1
    assert np.all(h == 5)
    free = np.nonzero(pivot < 0)[1].reshape(n, 2)
    basis = []
    for s in range(2):
        fr = free[:, s]
        x = np.zeros((n, 7), dtype=np.uint8)
        x[idx, fr] = 1
        for j in range(7):
            w = idx[pivot[:, j] >= 0]
            x[w, j] = NEG[R[w, pivot[w, j], fr[w]]]
        basis.append(x)
    t = np.arange(Q, dtype=np.uint8)
    out = np.empty((n, Q + 1, 7), dtype=np.uint8)
    out[:, 0] = basis[1]
    out[:, 1:] = ADD[basis[0][:, None, :], MUL[t[None, :, None], basis[1][:, None, :]]]
    return out


class Hexagon:
    """points 0..m-1 (in lexicographic order by leading position), lines m..2m-1 (sorted by their points)"""

    def __init__(self):
        self.pts = build_points()
        m = self.m = len(self.pts)
        assert m == (Q**6 - 1) // (Q - 1)
        self.keys = key(self.pts)
        assert np.all(np.diff(self.keys) > 0)
        L = np.empty((m, Q + 1), dtype=np.int32)
        count = 0
        t = np.arange(Q, dtype=np.uint8)
        for lo in range(0, m, 20000):
            points = self.pts[lo:lo + 20000]
            d = directions(points)
            pv = np.argmax(points != 0, axis=1)
            pd = np.argmax(d != 0, axis=2)
            # record a line at its least point
            bi, di = np.nonzero((pd > pv[:, None]) & (np.take_along_axis(points, pd, axis=1) == 0))
            d = normalize(d[bi, di])
            p = points[bi]
            on = ADD[p[:, None, :], MUL[t[None, :, None], d[:, None, :]]]
            ids = np.empty((len(p), Q + 1), dtype=np.int32)
            ids[:, :Q] = self.index(on.reshape(-1, 7)).reshape(len(p), Q)
            ids[:, Q] = self.index(d)
            ids.sort(axis=1)
            assert np.all(ids[:, 0] == lo + bi)
            L[count:count + len(p)] = ids
            count += len(p)
        assert count == m
        lk = L[:, 0].astype(np.int64) * m + L[:, 1]
        order = np.argsort(lk)
        self.linekey = lk[order]
        assert np.all(np.diff(self.linekey) > 0)
        self.lines = L[order]
        del L, lk, order

    def neighbours(self):
        m = self.m
        N = np.empty((2 * m, Q + 1), dtype=np.int32)
        N[m:] = self.lines
        flat = self.lines.ravel()
        assert np.all(np.bincount(flat, minlength=m) == Q + 1)
        order = np.argsort(flat, kind="stable")
        order //= Q + 1
        N[:m] = order.reshape(m, Q + 1)
        N[:m] += m
        return N

    def index(self, V):
        k = key(V)
        i = np.searchsorted(self.keys, k)
        assert np.all(self.keys[i] == k)
        return i.astype(np.int32)

    def permutation(self, matrix):
        """the collineation given by a 7x7 matrix, on points and lines"""
        m = self.m
        img = np.empty(m, dtype=np.int32)
        M = np.array(matrix, dtype=np.uint8).reshape(7, 7)
        for lo in range(0, m, 100000):
            points = self.pts[lo:lo + 100000]
            V = np.zeros_like(points)
            for i in range(7):
                for j in range(7):
                    if M[i, j]:
                        V[:, i] = ADD[V[:, i], MUL[M[i, j], points[:, j]]]
            assert np.all(on_quadric(V))
            img[lo:lo + 100000] = self.index(normalize(V))
        out = np.empty(2 * m, dtype=np.int32)
        out[:m] = img
        for lo in range(0, m, 100000):
            W = np.sort(img[self.lines[lo:lo + 100000]], axis=1)
            k = W[:, 0].astype(np.int64) * m + W[:, 1]
            i = np.searchsorted(self.linekey, k)
            assert np.all(self.linekey[i] == k) and np.array_equal(self.lines[i], W)
            out[m + lo:m + lo + 100000] = m + i
        return out


def encode_sparse6(out, n, M):
    """M: (n, k) neighbour array with sorted rows"""
    w = max(1, (n - 1).bit_length())
    head = bytearray(b":")
    if n < 258048:
        head.append(126)
        head.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    carry = np.zeros(0, dtype=np.uint8)
    previous = 0
    powers = np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
    for lo in range(0, n, 40000):
        rows = M[lo:lo + 40000]
        r, c = np.nonzero(rows < np.arange(lo, lo + len(rows))[:, None])
        if not len(r):
            continue
        v = r.astype(np.int64) + lo
        u = rows[r, c].astype(np.int64)
        before = np.concatenate([[previous], v[:-1]])
        previous = int(v[-1])
        jump = v - before
        size = 1 + (jump > 1)
        at = np.cumsum(size) - size
        items = np.zeros(int(size.sum()), dtype=np.int64)
        items[at + size - 1] = ((jump == 1).astype(np.int64) << w) | u
        far = jump > 1
        items[at[far]] = (1 << w) | v[far]
        bits = ((items[:, None] >> np.arange(w, -1, -1)) & 1).astype(np.uint8).ravel()
        bits = np.concatenate([carry, bits])
        whole = len(bits) // 6 * 6
        carry = bits[whole:].copy()
        out.write((bits[:whole].reshape(-1, 6) @ powers + 63).astype(np.uint8).tobytes())
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), dtype=np.uint8)])
        out.write(bytes([int(bits @ powers) + 63]))
    out.write(b"\n")


def main():
    H = Hexagon()
    m = H.m
    n = 2 * m
    N = H.neighbours()
    removed = np.zeros(n, dtype=bool)
    removed[REMOVED] = True
    assert removed.sum() == len(REMOVED) and not removed[:m].any()          # distinct lines
    ends = np.array(NEW, dtype=np.int64)
    partner = np.full(n, -1, dtype=np.int64)
    partner[ends[:, 0]] = ends[:, 1]
    partner[ends[:, 1]] = ends[:, 0]
    lost = np.zeros(n, dtype=np.int64)
    np.add.at(lost, N[removed].ravel(), 1)
    # every point of a deleted line lies on only one of them, and is in exactly one new edge, inside its line
    assert lost.max() == 1 and len(np.unique(ends)) == 2 * len(ends) == lost.sum()
    assert np.array_equal(partner >= 0, lost == 1)
    for a, b in NEW:
        assert np.any(removed[N[a]] & np.isin(N[a], N[b]))

    keep = np.nonzero(~removed)[0]
    nn = len(keep)
    assert nn == n - len(REMOVED)
    newid = np.full(n, -1, dtype=np.int32)
    newid[keep] = np.arange(nn)
    for lo in range(0, nn, 100000):
        old = keep[lo:lo + 100000]
        row = N[old]
        gone = removed[row]
        assert np.array_equal(gone.sum(axis=1), lost[old])
        row[gone] = partner[old][gone.any(axis=1)]
        row = newid[row]
        assert row.min() >= 0
        row.sort(axis=1)
        assert np.all(np.diff(row, axis=1) > 0)
        N[lo:lo + len(row)] = row            # in place: the new number of a vertex is at most its old one
    del partner, lost
    out = sys.stdout.buffer
    encode_sparse6(out, nn, N[:nn])
    del N
    for matrix in AUTOMORPHISMS:
        perm = newid[H.permutation(matrix)[keep]]
        assert perm.min() >= 0
        for lo in range(0, nn, 100000):
            out.write((" " if lo else "").encode() + " ".join(map(str, perm[lo:lo + 100000].tolist())).encode())
        out.write(b"\n")


if __name__ == "__main__":
    main()
