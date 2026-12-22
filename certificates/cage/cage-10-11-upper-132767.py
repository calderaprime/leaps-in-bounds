"""A 10-regular graph of girth 11 on 132,767 vertices, by excision from the incidence graph of the split Cayley hexagon
H(9) (10-regular, girth 12, 132,860 vertices), which this program builds itself.

H(9) here: its points are the points of the quadric a^2+be+cf+dg = 0 in PG(6,9), its lines the lines of the quadric
whose Grassmann coordinates satisfy the usual linear equations.  Vertices 0..m-1 are the points, m..2m-1 the lines.

REMOVED lists 93 lines of H(9) that are pairwise opposite (at distance 6 in the incidence graph).  They are deleted,
and the 10 points of each of them are joined in pairs by the new edges NEW.  Every such point loses one neighbour and
gets one, so the graph stays 10-regular.

Why the girth is at least 11.  A cycle without new edges lies in H(9), so has length at least 12.  The two ends of a
new edge are points of one deleted line, so every other path between them in H(9) minus that line has length at least
10: a cycle with one new edge has length at least 11.  Take two new edges x1y1 and x2y2 on two different deleted lines.
Every point of one line has exactly one point of the other at distance 4 (its projection) and is at distance 6 from the
rest, so a cycle through both edges has length at least 2 + 4 + 4 = 10, and it is 10 only if x1y1 and x2y2 are
projections of each other.  NEW is chosen so that this never happens.  Two edges on the same deleted line, or three or
more new edges, give longer cycles.  (The exact girth 11 is checked on the output.)

Output: the graph in sparse6."""
import sys
import numpy as np

Q = 9
# GF(Q) = GF(P)[t]/(reduction): t^DEG = the element LOW, elements are integers written in base P
P, DEG, LOW = (3, 2, 1)

# the deleted lines (vertex numbers) and the new edges (pairs of points)
REMOVED = [66449, 66509, 67295, 68066, 68126, 68136, 68933, 70488, 70498, 70508, 71317, 72915, 72958, 73704, 75157, 78057, 78069, 78783, 80245, 80271, 81715, 82406, 82466, 83139, 83144, 83185, 83192, 83198, 83213, 83895, 84604, 84615, 85373, 86071, 87550, 87561, 87595, 88254, 88264, 89721, 91212, 91910, 91933, 93382, 94160, 94822, 94863, 94893, 95607, 96281, 97078, 97764, 97784, 97792, 98541, 99271, 99929, 99937, 99994, 101422, 101434, 102899, 103573, 103588, 106503, 107259, 108722, 109444, 110199, 110211, 112342, 112400, 113091, 113815, 113838, 113872, 115287, 115321, 117468, 118229, 118958, 119648, 119701, 119716, 121105, 121836, 122584, 122622, 123326, 124028, 124030, 124072, 132820]
NEW = [(1, 46763), (7, 16031), (86, 18946), (163, 35331), (169, 50321), (170, 42675), (250, 60547), (405, 37597), (406, 22889), (407, 48706), (488, 36305), (648, 7571), (653, 13763), (735, 8224), (896, 29302), (1218, 48867), (1220, 30109), (1299, 10406), (1461, 50563), (1463, 63541), (1624, 56162), (1701, 13445), (1707, 12106), (1782, 61192), (1783, 21108), (1787, 50078), (1788, 37026), (1789, 7488), (1790, 58840), (1866, 20461), (1945, 34684), (1946, 56889), (2030, 45948), (2108, 30756), (2271, 28487), (2272, 14495), (2276, 23298), (2349, 21350), (2351, 26948), (2512, 12432), (2678, 16684), (2756, 24837), (2758, 50971), (2918, 11295), (3005, 57132), (3078, 45424), (3083, 25483), (3086, 60222), (3165, 24029), (3240, 43402), (3329, 20949), (3405, 40322), (3407, 54057), (3408, 63061), (3491, 12757), (3572, 61677), (3645, 53981), (3646, 7004), (3652, 46517), (3811, 18218), (3812, 37918), (3975, 44938), (4050, 24508), (4051, 35573), (4374, 22647), (4458, 65405), (4621, 37842), (4701, 63950), (4785, 31162), (4786, 51294), (5023, 43078), (5029, 60705), (5105, 58597), (5186, 22166), (5188, 12027), (5192, 27436), (5349, 30834), (5353, 23859), (5591, 50000), (5676, 9518), (5757, 64269), (5833, 23215), (5839, 54381), (5840, 42993), (5995, 30351), (6076, 27520), (6159, 57056), (6163, 44615), (6241, 41376), (6319, 23702), (6320, 6684), (6324, 18623), (6682, 37518), (6686, 20701), (6760, 32704), (7008, 29626), (7009, 40406), (7088, 38167), (7168, 60301), (7248, 30272), (7327, 19731), (7573, 43324), (7733, 30920), (7814, 48216), (7820, 52603), (7900, 23294), (7974, 35894), (8058, 28325), (8221, 50566), (8225, 54218), (8300, 45020), (8381, 14088), (8387, 28573), (8460, 35327), (8544, 36867), (8704, 20135), (8710, 13681), (8870, 13928), (8873, 59815), (8951, 26544), (9110, 27598), (9116, 53730), (9194, 35569), (9196, 22971), (9358, 37353), (9517, 44864), (10001, 53495), (10162, 15791), (10164, 50400), (10243, 26302), (10327, 53895), (10329, 20378), (10330, 35734), (10404, 48783), (10485, 29782), (10486, 62733), (10566, 21353), (10567, 47409), (10571, 19357), (10647, 43804), (10652, 14170), (10732, 64923), (10892, 14978), (10896, 43160), (11052, 61442), (11055, 37115), (11058, 56160), (11136, 46840), (11137, 19435), (11221, 64274), (11302, 58512), (11303, 32815), (11463, 48540), (11545, 32539), (11621, 46674), (11708, 64437), (11782, 24268), (11870, 29214), (12029, 52107), (12031, 27681), (12105, 22164), (12111, 53654), (12187, 65006), (12353, 16924), (12516, 60064), (12518, 43564), (12594, 29381), (12754, 64681), (12756, 44456), (12835, 27354), (12836, 65485), (12842, 14822), (13275, 24510), (13280, 36952), (13442, 26130), (13524, 34437), (13526, 32137), (13600, 46596), (13601, 41536), (13768, 44533), (13769, 23049), (13925, 38651), (13927, 62574), (14086, 25807), (14090, 28410), (14091, 37358), (14254, 54299), (14336, 21109), (14410, 47970), (14491, 26303), (14492, 20783), (14497, 51702), (14736, 59659), (14817, 37601), (14820, 54871), (14900, 53250), (14982, 39431), (15058, 19895), (15065, 34519), (15306, 53086), (15307, 26708), (15467, 24026), (15547, 63709), (15628, 42108), (15705, 34195), (15790, 53734), (15792, 30194), (15951, 45950), (16035, 51620), (16036, 30998), (16272, 27030), (16276, 20379), (16355, 59898), (16434, 28733), (16603, 42185), (16760, 34272), (16839, 62167), (16843, 37760), (17084, 42024), (17168, 27924), (17247, 64107), (17325, 33468), (17412, 44216), (17491, 54224), (17492, 63059), (17570, 48139), (17575, 21841), (17652, 35413), (17657, 43074), (17734, 28000), (17737, 52764), (17811, 43811), (17813, 33544), (18216, 47168), (18547, 55597), (18621, 24673), (18624, 45831), (18625, 27513), (18627, 46432), (18705, 34681), (18707, 54543), (18790, 63300), (18869, 24832), (19113, 38086), (19192, 48542), (19272, 33220), (19733, 36297), (19813, 39217), (19891, 45347), (19892, 38087), (19977, 27922), (20138, 42512), (20222, 40403), (20377, 54702), (20380, 52187), (20457, 62571), (20703, 65403), (20789, 39757), (21187, 29457), (21269, 33868), (21349, 26873), (21354, 52347), (21515, 47974), (21761, 64678), (21997, 52924), (22077, 59573), (22247, 33141), (22564, 55026), (22652, 41705), (22725, 53169), (22729, 40162), (22806, 41379), (22893, 59902), (22970, 30350), (23050, 48545), (23212, 63705), (23299, 65324), (23461, 54544), (23703, 57701), (23861, 53407), (23942, 31159), (23945, 35333), (24426, 58273), (24429, 29787), (24433, 59415), (24588, 41621), (24672, 33301), (24836, 51861), (24915, 61843), (24919, 37431), (25075, 28811), (25076, 49353), (25081, 40488), (25238, 45268), (25402, 57381), (25485, 46518), (25487, 65001), (25560, 50567), (25804, 53652), (25808, 31650), (25810, 35491), (25971, 54059), (26300, 54627), (26467, 42022), (26865, 60220), (27028, 63138), (27191, 48381), (27434, 46757), (27435, 42914), (27675, 39510), (27756, 40812), (28165, 38811), (28168, 45668), (28813, 54463), (28891, 42671), (28898, 63464), (29297, 60711), (29458, 38492), (29461, 54140), (29462, 51866), (29539, 57215), (29542, 62163), (29783, 46114), (29865, 33950), (30025, 52267), (30110, 62657), (30187, 51458), (30269, 37350), (30270, 45953), (30348, 48463), (30432, 46597), (30518, 55114), (30760, 41295), (30838, 33140), (30997, 61199), (31083, 55756), (31161, 35815), (31644, 51216), (31645, 41218), (31648, 36546), (31814, 48785), (31893, 46030), (31895, 52847), (31973, 57137), (32131, 53085), (32134, 35735), (32299, 65246), (32540, 60307), (32701, 55357), (32703, 32895), (33389, 42676), (33545, 59328), (33546, 55843), (33630, 50157), (33709, 42433), (33794, 50894), (33869, 57702), (33948, 54870), (34036, 65245), (34193, 43243), (34194, 64756), (34353, 54704), (34361, 63791), (34434, 57297), (34518, 42756), (34601, 62495), (35003, 57053), (35246, 60139), (35571, 42267), (35575, 51210), (36224, 45666), (36378, 62414), (36950, 47732), (37030, 46192), (37432, 54948), (37435, 63302), (37675, 60548), (37676, 56573), (37677, 45505), (37678, 47484), (37763, 62251), (37920, 46917), (38002, 62974), (38079, 41377), (38160, 43967), (38244, 48462), (38330, 49677), (38405, 59249), (38567, 45105), (38729, 41055), (39214, 51380), (39434, 51864), (39598, 49679), (39758, 48054), (39760, 61522), (39837, 51621), (40327, 55194), (40565, 52190), (40646, 53408), (40811, 47245), (40893, 51055), (41053, 50805), (41297, 48865), (41374, 57623), (41378, 47572), (41458, 48140), (41618, 63866), (41947, 53973), (42106, 62002), (42191, 64432), (42347, 51535), (42352, 64679), (42588, 65327), (42916, 58509), (43075, 61360), (43157, 54708), (43730, 53004), (44051, 62166), (44455, 58031), (44538, 64843), (44695, 46111), (44859, 56814), (45023, 56241), (45106, 50647), (45342, 48624), (45512, 55836), (45836, 54952), (46113, 62894), (46269, 54706), (47165, 58677), (47246, 64918), (47653, 62084), (47730, 58758), (47976, 58104), (48375, 60145), (48464, 54626), (49026, 52518), (49106, 60463), (50486, 57458), (51296, 53896), (51699, 60631), (51703, 56973), (51860, 60057), (52264, 55674), (52271, 64353), (52760, 61117), (53409, 64761), (53487, 61679), (54054, 59657), (54710, 64839), (55112, 64114), (55351, 64921), (55520, 64439), (56329, 62655), (56646, 64272), (57216, 62975), (57383, 61764), (57780, 62329), (58110, 63298), (58429, 60954), (66015, 66020), (66016, 66021), (66017, 66426), (66018, 66023), (66019, 66022)]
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
