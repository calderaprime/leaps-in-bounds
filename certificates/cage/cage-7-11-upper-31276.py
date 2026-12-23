"""A 7-regular graph of girth 11 on 31,276 vertices, by excision from Hashimoto's graph H_1(7) (7-regular, girth 12,
31,458 vertices), which this program builds itself inside the incidence graph of the split Cayley hexagon H(7).

H(7) here: its points are the points of the quadric a^2+be+cf+dg = 0 in PG(6,7), its lines the lines of the quadric
whose Grassmann coordinates satisfy the usual linear equations.  Vertices 0..m-1 are the points, m..2m-1 the lines.

H_1(7) (K. Hashimoto's construction of a q-regular graph of girth 12 on 2(q^5-3q^3-q^2) vertices, as an induced
subgraph of H(q)): delete the lines meeting the 4-space S = {e = 0, f = a}, the points all of whose lines are deleted,
the points of the hyperplane a + c + 2 f = 0 and the lines inside it.  Every remaining point is on exactly one deleted
line and every remaining line has exactly one deleted point (checked below), so the rest is 7-regular; as a subgraph
of H(7) it has girth at least 12.

The excision.  REMOVED lists 182 further vertices (numbers in H(7)): the 7 neighbours in H_1(7) of a point c of H(7) that is not in H_1(7) (c is on 7 lines of H_1(7)), the 49 other neighbours of these 7 lines in H_1(7), and the 126 vertices of H_1(7) at the next level that lie behind 3 of the 7 lines.  Every remaining vertex with a
deleted neighbour has exactly one, and the remaining neighbours of each deleted vertex (an even number) are joined in
pairs by the new edges NEW, so the graph stays 7-regular.

Why the girth is at least 11.  A cycle without new edges lies in H_1, so has length at least 12.  The two ends of a new
edge have a common deleted neighbour, so every other path between them in H_1 has length at least 10 (the same holds
for any two remaining neighbours of one deleted vertex).  Remaining neighbours of two different deleted vertices are at
distance at least 4 in H_1 minus the deleted vertices, and the pairs NEW are chosen (by a SAT solver) so that no two new
edges have both pairs of ends at distance exactly 4.  A cycle with t >= 2 new edges has t old paths between ends of new
edges, so its length is at least 2 + 4 + 5 for t = 2 and at least 3 + 3*4 for t >= 3.  (The exact girth 11 is checked on
the output.)

Output: the graph in sparse6."""
import sys
import numpy as np

Q = 7
# GF(Q) = GF(P)[t]/(reduction): t^DEG = the element LOW, elements are integers written in base P
P, DEG, LOW = (7, 1, 0)
LAM = 2

# the vertices deleted from H_1 (vertex numbers in H(Q)) and the new edges
REMOVED = [980, 990, 1000, 1003, 1013, 1016, 1026, 3481, 3488, 3495, 3502, 3509, 3516, 3523, 5980, 5987, 5994, 6001, 6008, 6015, 6022, 8479, 8486, 8493, 8500, 8507, 8514, 8521, 10635, 10642, 10649, 10656, 10663, 10670, 10677, 13134, 13141, 13148, 13155, 13162, 13169, 13176, 15633, 15640, 15647, 15654, 15661, 15668, 15675, 19917, 19923, 19938, 20016, 20037, 20683, 20702, 20711, 20903, 20930, 21181, 21212, 21230, 21696, 21718, 21722, 22533, 22557, 22714, 22994, 23052, 23331, 23567, 23642, 23860, 23904, 23987, 24266, 24751, 24953, 24969, 25249, 25377, 25440, 25485, 25785, 25839, 25907, 26091, 26326, 26342, 26615, 26652, 26776, 26778, 26779, 26780, 26781, 26782, 26783, 26848, 26849, 26850, 26851, 26852, 26853, 26922, 26944, 27015, 27034, 27035, 27036, 27037, 27039, 27040, 27108, 27206, 27332, 27710, 28004, 28326, 28487, 28627, 28830, 28942, 29110, 29717, 29778, 29838, 30008, 30149, 30265, 30354, 30535, 30610, 30663, 31066, 31348, 31440, 31522, 31963, 32272, 32288, 32538, 32702, 32875, 33244, 33292, 33502, 33605, 33681, 33958, 34397, 34596, 34696, 34827, 34870, 35064, 35130, 35286, 35477, 35600, 35635, 35724, 35890, 36167, 36268, 36350, 36444, 36721, 36773, 36831, 36946, 36958, 37245, 37392, 37760, 37798, 37877, 38183, 38345, 38409, 38714]
NEW = [(39, 10123), (41, 5559), (51, 1563), (53, 8900), (134, 17451), (137, 8777), (161, 4701), (165, 11031), (196, 10520), (200, 11295), (202, 13632), (261, 19411), (263, 7666), (264, 5764), (374, 13777), (378, 14292), (400, 5703), (449, 2531), (488, 18749), (513, 2067), (522, 17973), (533, 14578), (564, 6797), (570, 16056), (582, 12780), (625, 1745), (690, 4084), (719, 7582), (721, 18418), (761, 16138), (780, 2413), (789, 13347), (795, 17594), (838, 6162), (846, 4886), (855, 18170), (882, 9465), (915, 4399), (918, 2533), (957, 10207), (962, 11843), (1040, 17081), (1052, 1143), (1058, 5953), (1112, 5841), (1122, 1234), (1154, 10917), (1200, 15425), (1213, 1304), (1243, 15469), (1288, 15443), (1312, 6042), (1398, 12393), (1406, 11988), (1439, 4381), (1459, 5120), (1476, 5528), (1489, 7116), (1515, 2395), (1525, 12955), (1533, 8890), (1612, 1815), (1631, 11861), (1644, 4784), (1656, 14742), (1718, 2594), (1762, 6174), (1764, 5205), (1800, 15245), (1823, 7894), (1848, 7097), (1907, 10540), (1937, 10364), (1952, 16556), (1963, 14515), (2003, 12540), (2064, 4340), (2126, 2870), (2132, 11163), (2160, 2653), (2169, 15277), (2236, 3780), (2241, 9085), (2270, 19390), (2278, 2591), (2332, 3081), (2343, 18859), (2353, 5536), (2381, 4161), (2410, 18200), (2592, 6204), (2626, 19000), (2629, 13467), (2657, 16064), (2658, 19221), (2712, 4305), (2722, 6382), (2735, 5598), (2774, 16403), (2787, 19106), (2866, 11285), (2885, 19310), (2924, 15971), (2968, 11084), (2980, 18856), (3005, 7100), (3014, 17108), (3025, 9586), (3065, 16173), (3068, 9666), (3111, 4661), (3128, 8933), (3211, 12566), (3231, 16252), (3253, 11497), (3272, 9593), (3287, 18561), (3330, 11199), (3338, 12019), (3347, 17375), (3379, 4017), (3388, 3646), (3437, 8310), (3453, 8346), (3461, 3550), (3544, 8325), (3604, 10874), (3614, 15549), (3619, 19529), (3635, 13218), (3669, 10622), (3692, 8245), (3705, 13127), (3751, 19029), (3793, 14452), (3805, 10057), (3898, 4806), (3931, 9022), (3940, 18724), (3981, 14298), (4025, 13879), (4055, 9725), (4066, 10463), (4097, 11866), (4107, 18405), (4152, 9999), (4237, 14940), (4254, 15848), (4259, 7235), (4266, 18882), (4292, 5620), (4315, 15072), (4356, 11237), (4481, 8064), (4492, 17782), (4559, 10187), (4605, 11473), (4618, 12495), (4624, 6126), (4728, 15946), (4733, 16267), (4763, 17155), (4802, 16475), (4807, 18448), (4890, 13786), (4892, 6159), (4902, 17696), (4904, 5174), (4905, 12897), (5023, 7631), (5083, 16593), (5084, 11188), (5086, 11392), (5130, 18299), (5143, 9664), (5154, 11741), (5163, 17715), (5211, 13564), (5223, 15272), (5266, 13911), (5279, 18370), (5358, 9136), (5362, 7110), (5377, 18668), (5416, 6297), (5433, 7848), (5476, 8707), (5486, 18339), (5496, 19342), (5556, 11532), (5603, 14335), (5705, 19455), (5723, 11611), (5745, 6515), (5793, 13066), (5819, 15603), (5854, 8437), (5924, 13239), (5945, 15528), (6036, 15458), (6073, 16993), (6096, 15515), (6106, 13057), (6111, 16994), (6243, 19436), (6253, 11489), (6272, 9369), (6390, 14480), (6423, 13706), (6432, 17774), (6443, 12593), (6492, 14230), (6530, 11113), (6578, 7871), (6593, 6882), (6597, 18987), (6644, 7505), (6729, 12399), (6751, 12219), (6784, 12753), (6807, 18513), (6877, 10965), (6911, 18543), (6919, 14370), (6973, 12705), (6984, 18323), (7186, 14764), (7200, 8051), (7232, 14101), (7233, 15829), (7267, 18701), (7343, 14326), (7347, 8534), (7348, 17652), (7378, 12664), (7384, 11140), (7443, 19047), (7445, 12308), (7515, 11800), (7528, 19155), (7565, 13430), (7609, 8592), (7621, 17856), (7646, 16725), (7697, 16085), (7715, 8090), (7758, 11370), (7771, 17830), (7858, 19010), (7977, 17421), (8020, 15791), (8028, 9870), (8112, 16114), (8191, 15627), (8224, 17016), (8255, 10908), (8260, 16925), (8416, 10747), (8425, 13320), (8445, 15716), (8470, 10802), (8531, 14885), (8581, 17848), (8648, 14517), (8658, 15153), (8671, 11806), (8696, 12217), (8735, 17128), (8745, 16130), (8813, 16551), (8946, 14879), (8956, 19240), (8997, 13386), (9005, 12927), (9040, 15230), (9070, 15348), (9089, 18675), (9145, 12023), (9265, 13655), (9308, 15036), (9342, 11960), (9351, 12785), (9374, 13726), (9411, 12216), (9452, 17423), (9476, 19258), (9724, 11952), (9759, 18096), (9762, 10975), (9835, 11834), (9840, 18901), (9874, 16278), (9876, 15781), (9923, 17441), (10018, 18173), (10074, 10344), (10101, 15771), (10113, 17299), (10147, 18783), (10158, 12086), (10195, 11072), (10238, 13930), (10243, 16484), (10256, 11425), (10289, 12356), (10346, 18129), (10405, 14579), (10469, 19388), (10529, 17986), (10543, 14699), (10556, 14155), (10596, 13224), (10714, 16833), (10726, 13309), (10752, 17014), (10817, 15710), (10828, 15558), (10838, 15619), (10939, 12549), (11122, 18843), (11150, 12661), (11207, 11387), (11227, 18188), (11448, 17641), (11563, 13605), (11581, 19478), (11738, 16163), (11944, 19068), (11995, 17254), (12084, 18795), (12087, 15046), (12156, 12615), (12158, 15233), (12254, 15959), (12344, 19041), (12412, 17634), (12510, 18030), (12677, 17509), (12738, 13680), (12838, 17487), (12885, 14716), (13020, 13278), (13111, 13294), (13206, 19525), (13244, 17083), (13360, 16371), (13425, 18808), (13576, 14791), (13614, 19282), (13730, 17484), (13940, 17273), (13965, 16722), (13981, 15878), (14093, 17605), (14117, 18765), (14233, 14828), (14391, 16376), (14449, 18402), (14481, 18503), (14576, 17948), (14754, 19266), (14837, 18182), (14904, 19359), (15002, 17392), (15104, 15840), (15110, 17817), (15170, 18646), (15197, 16647), (15379, 18714), (15399, 16829), (15698, 16921), (15755, 16204), (15758, 17315), (15917, 17690), (16088, 18065), (16222, 17168), (16585, 18361), (16658, 17340), (19900, 23138), (19904, 26919), (19935, 23176), (20004, 24196), (20026, 24358), (20046, 24104), (20051, 24123), (20674, 22825), (20688, 26941), (20724, 22656), (20910, 23774), (20912, 27012), (20923, 26536), (20949, 23688), (21192, 27106), (21207, 22399), (21219, 22632), (21693, 23629), (21708, 23426), (21735, 25170), (22504, 26069), (22883, 24890), (23019, 26236), (23360, 25353), (24826, 33393), (25064, 31182), (25612, 30634), (25649, 32084), (25743, 30845), (25849, 33945), (26164, 30082), (26467, 29779), (26686, 32613), (26920, 26923), (26924, 26925), (26942, 26943), (26945, 26947), (27014, 27016), (27017, 27018), (27107, 27109), (27110, 27111), (27248, 27745), (27374, 27556), (27465, 27591), (27626, 28137), (27899, 28396), (28032, 28690), (28060, 28235), (28256, 28767), (28704, 37559), (28935, 37952), (28998, 38738), (29166, 37166), (29661, 32431), (29880, 33205), (30209, 33031), (30375, 33761), (30471, 33743), (30766, 32191), (30911, 32810), (30996, 32935), (31027, 32760), (31310, 33314), (31486, 33421), (32001, 35949), (32520, 35205), (33070, 36107), (34483, 37636), (34506, 36474), (34578, 38109), (34667, 38593), (34788, 38051), (34915, 37424), (34994, 37909), (35144, 38008), (35269, 38500), (35412, 37312), (35564, 36694), (35717, 38471), (35781, 37279), (36006, 38248), (36059, 37141), (36138, 36591), (36241, 37073)]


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
    pts = H.pts
    # Hashimoto's H_1: what is deleted from H(Q)
    S = (pts[:, 4] == 0) & (pts[:, 5] == pts[:, 0])
    L1 = S[H.lines].any(axis=1)
    P1 = L1[N[:m] - m].all(axis=1)
    PH = ADD[ADD[pts[:, 0], pts[:, 2]], MUL[LAM, pts[:, 5]]] == 0
    LH = PH[H.lines].all(axis=1)
    base = np.concatenate([P1 | PH, L1 | LH])
    assert np.all(base[N[~base]].sum(axis=1) == 1)                 # H_1 is Q-regular
    assert 2 * m - base.sum() == 2 * (Q**5 - 3 * Q**3 - Q**2)
    cut = np.zeros(n, dtype=bool)
    cut[REMOVED] = True
    assert cut.sum() == len(REMOVED) and not (cut & base).any()
    removed = base | cut
    ends = np.array(NEW, dtype=np.int64)
    partner = np.full(n, -1, dtype=np.int64)
    partner[ends[:, 0]] = ends[:, 1]
    partner[ends[:, 1]] = ends[:, 0]
    lost = cut[N].sum(axis=1)
    lost[removed] = 0
    # a remaining vertex loses at most one neighbour in the excision and is then in exactly one new edge,
    # whose other end is a neighbour of the same deleted vertex
    assert lost.max() == 1 and len(np.unique(ends)) == 2 * len(ends) == lost.sum()
    assert np.array_equal(partner >= 0, lost == 1) and not removed[ends].any()
    for a, b in NEW:
        assert np.any(cut[N[a]] & np.isin(N[a], N[b]))

    keep = np.nonzero(~removed)[0]
    nn = len(keep)
    assert nn == n - base.sum() - len(REMOVED)
    newid = np.full(n, -1, dtype=np.int64)
    newid[keep] = np.arange(nn)
    row = N[keep].astype(np.int64)
    gone = cut[row]
    row[gone] = partner[keep][gone.any(axis=1)]
    row = newid[row]                                               # the neighbour deleted in H_1 becomes -1
    row.sort(axis=1)
    assert np.all(row[:, 0] == -1) and row[:, 1].min() >= 0
    row = row[:, 1:]
    assert row.shape == (nn, Q) and np.all(np.diff(row, axis=1) > 0)
    encode_sparse6(sys.stdout.buffer, nn, row)


if __name__ == "__main__":
    main()
