"""A 19-regular graph of girth 9 on 2,829,888 vertices: excision of pairs of point orbits, with a parity fix for odd degree, from a
class-cycle graph on the split Cayley hexagon H(17)  
(found by a team of Claude agents, Fable 5.2 and Opus 5.5, AI agents).

BASE (19-regular, girth 9, 2,839,714 vertices).  Van Maldeghem coordinates of H(17) (De Kaey, Offer, Van Maldeghem, Innov.
Incidence Geom. 4 (2006), restricted to F_17, with a sign corrected): points (a,l,a1,l1,x), lines [k,b,k1,b1,y], incident iff
  x = ka+b,  a1 = ka^2+b1+2ab,  l = -ka^3+y-3a^2b-3ab1,  l1 = k^2a^3+k1+3ab^2+3ka^2b-3a1x-kl.
These are the points and lines opposite a flag of H(17): a 17-regular bipartite graph of girth 12.  The points (a,l,a1,l1,*) form a
point class, the lines [k,b,k1,b1,*] a line class.  Added on every class a 17-cycle: x ~ x +- C[a] = x +- 1 on point classes,
y ~ y +- D[b] on line classes, D = (3,5,...,3,5,6): a rule for q = 1 mod 4 with a proof of girth 9 (this base is the graph
of the certificate cage-19-9-upper-2839714).
EXCISION.  H = <T_l1(1), T_a1(1)> (T_l1: l1 + 1 on points, k1 + 1 on lines; T_a1: (a, l-3a, a1+1, l1, x), [k, b, k1+3b, b1+1, y]),
order 289, preserves the base and acts freely.
The degree 19 is odd, so a deleted point leaves an odd number of neighbours.  A MOVE deletes two points W, W2 with a = 0 and their
whole H-orbits (578 points).  At W one line L* through W is left out, the other 16 lines through W are joined in pairs and the two
class neighbours of W are joined; the same at W2 with its line L*2; L* and L*2 are joined to each other (the cross edge).  L* and L*2
are classmates (same line class) at class distance 8, i.e. antipodes on the class cycle, and W2 is the point with a = 0 on that
classmate of L*.  17 moves = 34 orbit representatives below; PAIRS lists the new edges of each representative as u1, v1, u2, v2, ...
(on the first representative of a move the cross edge comes first); all new edges are the images under H of the listed ones.
2,839,714 - 9,826 = 2,829,888 vertices (value before: 2,839,714).
Each new edge orbit was added only when its two ends were at distance >= 8 in the current graph and no cycle of length <= 8 passed
through them afterwards; after each move no cycle of length <= 8 passed through any re-paired representative (by the search program).  This is the neighbour re-pairing of Exoo, Goedgebeur, Jooken, Stubbe and Van den Eede
(arXiv:2511.07247) on whole group orbits.  Girth exactly 9: computer-verified (vfy6 from all orbit representatives), not proved.
OUTPUT: sparse6 on the first line, then 2 automorphisms (T_l1(1), T_a1(1) restricted to the survivors), one per line, as the images of
vertices 0..n-1.  Survivors in increasing order of their base index: points (((rank(a)*q+l)*q+a1)*q+l1)*q+x, lines NP + the same in
(rank(k),b,k1,b1,y) (rank = position among the kept values).
"""
import sys
import numpy as np

Q = 17
DROP_A = ()
DROP_K = ()
C = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
D = [3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 6]
REPS = [39311, 69010, 78611, 24653, 63881, 14853, 24576, 54207, 19663, 49311, 29487, 59203, 4916, 34411, 63873, 15015, 9832, 44376, 58968, 10008, 73700, 19878, 9831, 39411, 4919, 39565, 34401, 68945, 49137, 78734, 4923, 39433, 6, 34601]
EDGE_LIST = True     # PAIRS[i] = the new edges (a b a b ...) that come with the deleted orbit of REPS[i], all transported by H
PAIRS = [
    [2459687, 2459693, 1454256, 1540089, 1625922, 1706842, 1792675, 1873595, 2040348, 2793193, 1959428, 2126181, 2207101, 2292934, 2373854, 2540607, 2626440, 2707360],
    [69011, 69009, 1458019, 1540673, 1623327, 1705981, 1788635, 1876202, 2041510, 2795222, 1958856, 2124164, 2206818, 2289472, 2377039, 2542347, 2625001, 2707655],
    [1605989, 1605978, 78612, 78610, 1434612, 1522757, 1689221, 1855685, 2188613, 2604773, 1772453, 1938917, 2022149, 2271845, 2105381, 2355077, 2438309, 2688005, 2521541, 2771237],
    [24654, 24652, 1436046, 1855963, 1521012, 2605918, 1770997, 2190914, 2105948, 2520952, 1686031, 1936016, 2020982, 2270967, 2355933, 2440899, 2690884, 2770937],
    [1813199, 1813189, 63882, 63880, 1478826, 1566104, 1648469, 1730834, 1982842, 2147572, 2234850, 2317215, 2399580, 2481945, 1900477, 2065207, 2569223, 2651588, 2733953, 2816318],
    [14854, 14852, 1480550, 1981965, 1564938, 2150741, 1649326, 2314604, 1733714, 2483380, 1897577, 2398992, 2066353, 2235129, 2567768, 2652156, 2731631, 2816019],
    [2058841, 2058847, 24577, 24575, 1558871, 1728803, 1473905, 1893822, 1643837, 1808856, 1978788, 2143807, 2228773, 2313739, 2393792, 2478758, 2563724, 2643777, 2728743, 2813709],
    [54208, 54206, 1476512, 1558299, 1808573, 2564308, 1644999, 1895273, 1726786, 1977060, 2145547, 2227334, 2309121, 2395821, 2477608, 2646095, 2727882, 2814582],
    [1812612, 1812618, 19664, 19662, 1473904, 2480202, 1643258, 1727935, 1558581, 1892376, 2061730, 2226171, 1977053, 2644643, 2146407, 2310848, 2395525, 2559966, 2729320, 2813997],
    [49312, 49310, 1894116, 2143523, 1644709, 2062025, 1476800, 1726207, 2392930, 2810246, 2311432, 2560839, 1558298, 1975614, 2229934, 2647250, 2479341, 2728748],
    [2216636, 2216642, 29488, 29486, 1464080, 1549335, 1634590, 1800187, 1885442, 2552743, 1714932, 1965784, 2051039, 2136294, 2301891, 2387146, 2467488, 2637998, 2718340, 2803595],
    [59204, 59202, 1550208, 1801349, 1468132, 1719273, 1632284, 2801000, 1883425, 2549859, 2134566, 2303631, 2467783, 2636848, 1965501, 2052490, 2385707, 2718924],
    [2607937, 2607943, 4917, 4915, 1686027, 1937457, 1518407, 2272697, 1602217, 2356507, 1434597, 2691747, 1769837, 2188887, 1853647, 2021267, 2105077, 2440317, 2524127, 2775557],
    [34412, 34410, 1520436, 1605980, 1686611, 2774118, 1852786, 2023874, 1434892, 1772155, 1938330, 2104505, 2190049, 2356224, 2270680, 2436855, 2522399, 2688574],
    [1861173, 1861163, 63874, 63872, 1439522, 2694649, 1773895, 1943538, 1609165, 2529919, 1526800, 2360276, 1691530, 2442641, 2025903, 2612284, 2108268, 2195546, 2277911, 2777014],
    [15016, 15014, 1444136, 1607999, 1776775, 1940638, 2109414, 2695217, 1692387, 2278190, 1523611, 2193802, 2025026, 2362578, 2442053, 2526441, 2610829, 2779605],
    [1953931, 1953938, 1449337, 1617535, 1701634, 1785733, 2122129, 2285414, 1869832, 2369513, 1533436, 2453612, 2038030, 2537711, 2201315, 2705909, 2621810, 2790008],
    [44377, 44375, 1533154, 2035147, 1700485, 1867816, 2121269, 2623262, 1451945, 2785680, 2202478, 2288600, 1619276, 2369809, 1786607, 2455931, 2537140, 2704471],
    [1565814, 1565804, 58969, 58967, 2068096, 2150172, 1478825, 1981107, 1647890, 2232248, 1729966, 2565465, 2314324, 2401313, 1816955, 2652454, 1899031, 2483389, 2734530, 2816606],
    [10009, 10007, 1481705, 1813188, 1897287, 2233683, 1649903, 2317782, 1981386, 2481067, 2065485, 2149584, 2565166, 2649265, 1734002, 2401881, 2733364, 2817463],
    [2449579, 2449568, 73701, 73699, 1444437, 1781122, 1864065, 2532522, 1698179, 2112894, 1532293, 2200750, 2366636, 2698408, 1947008, 2615465, 1615236, 2283693, 2029951, 2781351],
    [19879, 19877, 1866655, 2614009, 1448183, 2534245, 1781978, 2115773, 1527947, 1946419, 2200450, 2280214, 2364891, 2698686, 1697301, 2031096, 1612624, 2783363],
    [2785095, 2785101, 9833, 9830, 1528523, 1612622, 1949018, 2117216, 1696721, 1864919, 1444424, 1780820, 2196402, 2448699, 2033117, 2280501, 2532798, 2700996, 2364600, 2616897],
    [1779670, 2032256, 1698750, 1946423, 1612917, 2618348, 1446164, 2446682, 1531997, 1865503, 2113176, 2365762, 2199009, 2532515, 2279929, 2699268],
    [2287436, 2287443, 4920, 4918, 1952196, 2455056, 1868386, 2371246, 1449336, 1784576, 1533146, 1616956, 2036006, 2538866, 2119816, 2622676, 2203626, 2706486, 1700766, 2790296],
    [39567, 39563, 1620431, 2706782, 1453678, 1953937, 1787184, 2120690, 1534598, 2620949, 1868104, 2201610, 1701351, 2368363, 2034857, 2535116, 2454196, 2787702],
    [1972432, 1972439, 34402, 34400, 1468994, 2224151, 1554538, 1640082, 1720713, 2304782, 1886888, 2390326, 2475870, 2556501, 1806257, 2642045, 2138607, 2722676, 2057976, 2808220],
    [68946, 68944, 1554256, 1889785, 1636910, 1807131, 1471602, 2390622, 2055093, 2726151, 2137747, 2473276, 2307968, 2638584, 1719564, 2555930, 2225314, 2808805],
    [2543210, 2543216, 49138, 49136, 1876487, 2293803, 1454258, 2125894, 1540669, 1957985, 1790076, 2207392, 1708578, 2456799, 1622167, 2624708, 2039483, 2375301, 2711119, 2792617],
    [78735, 78733, 1622751, 1789215, 1539519, 1705983, 1456287, 1872447, 1955679, 2626448, 2127056, 2210288, 2038911, 2293520, 2376752, 2459984, 2709680, 2792912],
    [2809948, 2809955, 4924, 4922, 1552798, 2390898, 1720418, 2307088, 1804228, 2642328, 1636608, 2223278, 1468988, 2726138, 2055658, 2139468, 1888038, 1971848, 2474708, 2558518],
    [39434, 39432, 1971277, 2471536, 1637771, 2557369, 1890357, 2724122, 1723604, 2223863, 1556851, 2138030, 1471018, 2057110, 2304783, 2638289, 1804524, 2390616],
    [2117503, 2117510, 7, 5, 1449335, 1616377, 1783419, 1866940, 1950461, 2284545, 2033982, 2368066, 2201024, 2702150, 1532856, 2451587, 1699898, 2535108, 2618629, 2785671],
    [34602, 34600, 1785160, 2369229, 1951335, 2454773, 1704529, 2288598, 2036879, 2535404, 1452810, 2787123, 1870704, 2620948, 1533441, 1618985, 2203054, 2706492]]

KEEP_A = [v for v in range(Q) if v not in DROP_A]
KEEP_K = [v for v in range(Q) if v not in DROP_K]
assert len(KEEP_A) == len(KEEP_K)
RANK_A = -np.ones(Q, dtype=np.int64); RANK_A[KEEP_A] = np.arange(len(KEEP_A))
RANK_K = -np.ones(Q, dtype=np.int64); RANK_K[KEEP_K] = np.arange(len(KEEP_K))
NP = len(KEEP_A) * Q**4
NL = len(KEEP_K) * Q**4
N0 = NP + NL
DEG = len(KEEP_K) + 2


def pcoords():
    i = np.arange(NP, dtype=np.int64)
    return [np.array(KEEP_A)[i // Q**4], (i // Q**3) % Q, (i // Q**2) % Q, (i // Q) % Q, i % Q]


def lcoords():
    i = np.arange(NL, dtype=np.int64)
    return [np.array(KEEP_K)[i // Q**4], (i // Q**3) % Q, (i // Q**2) % Q, (i // Q) % Q, i % Q]


def pid(c):
    return (((RANK_A[c[0]] * Q + c[1]) * Q + c[2]) * Q + c[3]) * Q + c[4]


def lid(c):
    return NP + (((RANK_K[c[0]] * Q + c[1]) * Q + c[2]) * Q + c[3]) * Q + c[4]


def line_through(a, l, a1, l1, x, k):
    b = (x - k * a) % Q
    b1 = (a1 - k * a * a - 2 * a * b) % Q
    y = (l + k * a**3 + 3 * a * a * b + 3 * a * b1) % Q
    k1 = (l1 + k * l - (k * k * a**3 + 3 * a * b * b + 3 * k * a * a * b) + 3 * a1 * x) % Q
    return [k, b, k1, b1, y]


def incident(P, L):
    a, l, a1, l1, x = P; k, b, k1, b1, y = L
    return ((x - k * a - b) % Q == 0) & ((a1 - k * a * a - b1 - 2 * a * b) % Q == 0) & \
           ((l + k * a**3 - y + 3 * a * a * b + 3 * a * b1) % Q == 0) & \
           ((l1 - k * k * a**3 - k1 - 3 * a * b * b - 3 * k * a * a * b + 3 * a1 * x + k * l) % Q == 0)


def base_adjacency():
    d0 = DEG - 2
    adj = np.full((N0, DEG), -1, dtype=np.int32)
    p = np.arange(NP, dtype=np.int64)
    a, l, a1, l1, x = pcoords()
    for j, k in enumerate(KEEP_K):
        Lc = line_through(a, l, a1, l1, x, np.full(NP, k, dtype=np.int64))
        assert incident([a, l, a1, l1, x], Lc).all()
        L = lid(Lc)
        adj[p, j] = L
        adj[L, RANK_A[a]] = p
    assert (adj[:, :d0] >= 0).all()
    Ca = np.array(C)[a]
    adj[p, d0] = p - x + (x + Ca) % Q
    adj[p, d0 + 1] = p - x + (x - Ca) % Q
    k, b, k1, b1, y = lcoords()
    w = NP + np.arange(NL, dtype=np.int64)
    Db = np.array(D)[b]
    adj[w, d0] = w - y + (y + Db) % Q
    adj[w, d0 + 1] = w - y + (y - Db) % Q
    return adj


def generators():
    a, l, a1, l1, x = pcoords()
    k, b, k1, b1, y = lcoords()
    g1 = np.concatenate([pid([a, l, a1, (l1 + 1) % Q, x]), lid([k, b, (k1 + 1) % Q, b1, y])]).astype(np.int32)
    g2 = np.concatenate([pid([a, (l - 3 * a) % Q, (a1 + 1) % Q, l1, x]), lid([k, b, (k1 + 3 * b) % Q, (b1 + 1) % Q, y])]).astype(np.int32)
    return [g1, g2]


def main():
    adj = base_adjacency()
    gens = generators()
    dele = np.zeros(N0, dtype=bool)
    tri = []
    for x0, pr in zip(REPS, PAIRS):
        orbit = {x0: np.array(pr, dtype=np.int64)}
        todo = [x0]
        while todo:
            y0 = todo.pop()
            for g in gens:
                z0 = int(g[y0])
                if z0 not in orbit:
                    orbit[z0] = g[orbit[y0]]
                    todo.append(z0)
        assert len(orbit) == Q * Q
        for y0, pp in orbit.items():
            assert not dele[y0] and len(pp) in (DEG, DEG - 1)   # DEG - 1: deleted together with an adjacent mate (edge mode)
            dele[y0] = True
            tri.append(np.column_stack([np.full(len(pp) // 2, y0), pp[0::2], pp[1::2]]))
    tri = np.concatenate(tri)
    for col_u, col_v in ((1, 2), (2, 1)):
        u = tri[:, col_u]; v = tri[:, col_v]; d = tri[:, 0]
        hit = adj[u] == d[:, None]
        assert (hit.sum(1) == 1).all(), "pair vertex not adjacent to the deleted vertex"
        adj[u, hit.argmax(1)] = v
    keep = np.nonzero(~dele)[0]
    new = -np.ones(N0, dtype=np.int64); new[keep] = np.arange(len(keep))
    A = np.empty((len(keep), DEG), dtype=np.int32)
    for s in range(0, len(keep), 1 << 19):
        A[s:s + (1 << 19)] = new[adj[keep[s:s + (1 << 19)]]]
    del adj
    assert (A >= 0).all()
    n = len(keep)
    parts = []
    step = 1 << 19
    for s in range(0, n, step):                  # edge keys hi * n + lo, built in chunks (memory)
        blk = A[s:s + step]
        src = np.arange(s, s + len(blk), dtype=np.int64)[:, None]
        m = src < blk
        parts.append(blk[m].astype(np.int64) * n + np.broadcast_to(src, blk.shape)[m])
    del A, blk, src, m
    keys = np.concatenate(parts)
    del parts
    keys.sort()
    assert len(keys) * 2 == DEG * n
    out = sys.stdout.buffer
    encode_sparse6(keys, n, out)
    del keys
    for g in gens:
        gi = new[g[keep]]
        assert (gi >= 0).all()
        out.write((" ".join(map(str, gi.tolist())) + "\n").encode("ascii"))
    out.flush()




def main_edges():
    """general form: delete the H-orbits of REPS; add the H-orbits of every listed edge (PAIRS[i] = a1 b1 a2 b2 ...); check that every
    survivor has degree DEG, no loop, no multiple edge; print sparse6 + generators"""
    adj = base_adjacency()
    gens = generators()
    dele = np.zeros(N0, dtype=bool)
    order = 1
    for x0 in REPS:
        orb = {int(x0)}; todo = [int(x0)]
        while todo:
            y0 = todo.pop()
            for g in gens:
                z0 = int(g[y0])
                if z0 not in orb: orb.add(z0); todo.append(z0)
        order = max(order, len(orb))
        for y0 in orb:
            assert not dele[y0]
            dele[y0] = True
    nk = set()
    for pr in PAIRS:
        for i in range(0, len(pr), 2):
            e0 = (min(pr[i], pr[i + 1]), max(pr[i], pr[i + 1]))
            if e0 in nk: continue
            orb = {e0}; todo = [e0]
            while todo:
                a, b = todo.pop()
                for g in gens:
                    e = (min(int(g[a]), int(g[b])), max(int(g[a]), int(g[b])))
                    if e not in orb: orb.add(e); todo.append(e)
            nk |= orb
    ne = np.array(sorted(nk), dtype=np.int64).reshape(-1, 2)
    assert (ne[:, 0] != ne[:, 1]).all() and not dele[ne].any(), "new edge with a deleted end or a loop"
    keep = np.nonzero(~dele)[0]
    new = -np.ones(N0, dtype=np.int64); new[keep] = np.arange(len(keep))
    n = len(keep)
    parts = []
    step = 1 << 19
    for s in range(0, N0, step):                   # surviving old edges, keys hi * n + lo in new ids
        blk = adj[s:s + step].astype(np.int64)
        src = np.arange(s, s + len(blk), dtype=np.int64)[:, None]
        m = (src < blk) & ~dele[np.broadcast_to(src, blk.shape)] & ~dele[blk]
        parts.append(new[blk[m]] * n + new[np.broadcast_to(src, blk.shape)[m]])
    del adj
    hi = new[ne[:, 1]]; lo = new[ne[:, 0]]
    parts.append(np.maximum(hi, lo) * n + np.minimum(hi, lo))
    keys = np.concatenate(parts)
    del parts
    keys.sort()
    assert (keys[1:] != keys[:-1]).all(), "multiple edge"
    deg = np.bincount(keys // n, minlength=n) + np.bincount(keys % n, minlength=n)
    assert (deg == DEG).all(), "not regular"
    out = sys.stdout.buffer
    encode_sparse6(keys, n, out)
    del keys
    for g in gens:
        gi = new[g[keep]]
        assert (gi >= 0).all()
        out.write((" ".join(map(str, gi.tolist())) + "\n").encode("ascii"))
    out.flush()


def encode_sparse6(keys, n, out):
    """keys = hi * n + lo, sorted"""
    width = max(1, (n - 1).bit_length())
    buf = bytearray(b":")
    if n < 63:
        buf.append(63 + n)
    elif n < 258048:
        buf.append(126); buf.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        buf.extend((126, 126)); buf.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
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


if __name__ == "__main__":
    if EDGE_LIST:
        main_edges(); sys.exit(0)
    main()
