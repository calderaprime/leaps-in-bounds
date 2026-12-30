"""A 14-regular graph of girth 9 on 681,239 vertices: orbit excision from a class-cycle graph on the split Cayley hexagon H(13)
(found by a team of Claude agents, Fable 5.2 and Opus 5.5, AI agents).

BASE (14-regular, girth 9, 685,464 vertices).  Van Maldeghem coordinates of H(q), q = 13 prime (De Kaey, Offer, Van Maldeghem,
Innov. Incidence Geom. 4 (2006), restricted to F_q, with a sign corrected): points (a,l,a1,l1,x), lines [k,b,k1,b1,y], incident iff
  x = ka+b,  a1 = ka^2+b1+2ab,  l = -ka^3+y-3a^2b-3ab1,  l1 = k^2a^3+k1+3ab^2+3ka^2b-3a1x-kl.
These are the points and lines opposite a flag of H(q): a q-regular bipartite graph of girth 12.  Kept: points with a not in DROP_A,
lines with k not in DROP_K (|DROP_A| = |DROP_K|).  The points (a,l,a1,l1,*) form a point class, the lines [k,b,k1,b1,*] a line class.
Added on every class a q-cycle: x ~ x +- C[a] on point classes, y ~ y +- D[b] on line classes (class rule chosen so that
the two families A and B of 8-cycles never close, and so that the a = 0 points can be excised).  Girth 9 of the base is
computer-verified (BFS from all orbit representatives under the generators below, by two programs).
EXCISION.  H = <T_l1(1), T_a1(1)> (T_l1: l1 + 1 on points, k1 + 1 on lines; T_a1: (a, l-3a, a1+1, l1, x), [k, b, k1+3b, b1+1, y]),
order q^2, preserves the base and acts freely.  For each of the 25 orbit representatives x below (a = 0 points) the whole orbit H.x is
deleted, and the 14 neighbours of each deleted point g.x are joined in pairs, the images under g of the pairs listed with x.  Each new
edge {u,v} was chosen with every other u-v path of length >= 8, tested in the current graph by the search program; the result was
re-checked independently (no cycle of length <= 8 through any H-orbit representative).  Girth: computer-verified, not proved.
OUTPUT: sparse6 on the first line, then 2 automorphisms (T_l1(1), T_a1(1) restricted to the survivors), one per line, as the images of
vertices 0..n-1.  Survivors in increasing order of their base index: points (((rank(a)*q+l)*q+a1)*q+l1)*q+x, lines NP + the same in
(rank(k),b,k1,b1,y) (rank = position among the kept values).
"""
import sys
import numpy as np

Q = 13
DROP_A = (1,)
DROP_K = (0,)
C = [2, 6, 2, 2, 2, 6, 2, 6, 6, 2, 6, 6, 6]
D = [6, 2, 2, 6, 5, 2, 2, 5, 3, 4, 2, 3, 5]
REPS = [7, 10, 2204, 2207, 2208, 4401, 6598, 8795, 8798, 10992, 13186, 13189, 13190, 15383, 15386, 15389, 15390, 17586, 19780, 21974, 21977, 24174, 24175, 26371, 26372]
PAIRS = [
    [415233, 586599, 529477, 358111, 672282, 500916, 615160, 443794, 558038, 386672, 472355, 643721, 9, 5],
    [364702, 421824, 393263, 450385, 478946, 536068, 507507, 564629, 593190, 650312, 621751, 678873, 12, 8],
    [415741, 588121, 530661, 358281, 674311, 501931, 616851, 444471, 559391, 387011, 473201, 645581, 2206, 2202],
    [364872, 422332, 393602, 451062, 479792, 537252, 508522, 565982, 594712, 652172, 623442, 680902, 2209, 2205],
    [367069, 596909, 395799, 539449, 424529, 568179, 453259, 683099, 481989, 625639, 510719, 654369, 2197, 2206],
    [445148, 558547, 587446, 474047, 358451, 616345, 502946, 387350, 645244, 529648, 416249, 674143, 4403, 4399],
    [445825, 559900, 586771, 472696, 358621, 615839, 501764, 387689, 644907, 530832, 416757, 673975, 6600, 6596],
    [417265, 588293, 529819, 358791, 673807, 502779, 615333, 444305, 559056, 388028, 473542, 644570, 8797, 8793],
    [365382, 423856, 394619, 450896, 480133, 536410, 509370, 565647, 594884, 651161, 621924, 680398, 8800, 8796],
    [444982, 558212, 587618, 474388, 358961, 617024, 501597, 388367, 644233, 531003, 415576, 673639, 10994, 10990],
    [352540, 523399, 382115, 552974, 409493, 580352, 439068, 637305, 466446, 666880, 496021, 609927, 13188, 13184],
    [445659, 559565, 586943, 473037, 359131, 616518, 502612, 388706, 643896, 529990, 416084, 673471, 13191, 13187],
    [361328, 390903, 418281, 447856, 475234, 504809, 532187, 561762, 589140, 618715, 646093, 675668, 13192, 13188],
    [352710, 609421, 380257, 639165, 410001, 524583, 437548, 552130, 467292, 581874, 494839, 666712, 15385, 15381],
    [416592, 588465, 531174, 359301, 673303, 501430, 616012, 444139, 558721, 386848, 473883, 645756, 15388, 15384],
    [365892, 423183, 393439, 450730, 480474, 537765, 508021, 565312, 595056, 652347, 622603, 679894, 15391, 15387],
    [368089, 597253, 395636, 539962, 425380, 567509, 452927, 682091, 482671, 624800, 510218, 654544, 15379, 15388],
    [366062, 423691, 393778, 451407, 479123, 536752, 509036, 566665, 594381, 652010, 622097, 679726, 17588, 17584],
    [445493, 559230, 587115, 473378, 359641, 617197, 501263, 387526, 645082, 531345, 415411, 672967, 19782, 19778],
    [353220, 610100, 381274, 582046, 409328, 523741, 437382, 551795, 467633, 638154, 495687, 666208, 21976, 21972],
    [415919, 588637, 530332, 359811, 672799, 502278, 616691, 443973, 558386, 387865, 474224, 644745, 21979, 21975],
    [416427, 587962, 531516, 359981, 672631, 501096, 616185, 444650, 559739, 388204, 472873, 644408, 24176, 24172],
    [362178, 590159, 390401, 618382, 418624, 646605, 446847, 674828, 475070, 503293, 533713, 561936, 24177, 24173],
    [445327, 558895, 587287, 473719, 360151, 615679, 502111, 388543, 644071, 530503, 416935, 672463, 26373, 26369],
    [362348, 390740, 419132, 447524, 475916, 504308, 532700, 561092, 589484, 617876, 646268, 674660, 26374, 26370]]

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
    main()
