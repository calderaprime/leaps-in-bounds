"""Excision of the incidence graph of the split Cayley hexagon H(11) (girth 12, 12-regular, 354312 vertices): delete the 59 vertices listed in REMOVED (the 12 geodesics of length 6 between two opposite points u = 0 and v, except three middle vertices) and join the 576 dangling neighbours by the 288 new edges in NEW. Every new edge joins two vertices at distance >= 10 in the graph after deletion and the new edges create no shorter cycles together, so the result is 12-regular of girth 11 on 354253 vertices."""
import itertools
import sys
from collections import deque

def field_tables(order):
    prime, degree, low_terms = {
        3: (3, 1, 0), 4: (2, 2, 3), 5: (5, 1, 0), 7: (7, 1, 0), 8: (2, 3, 3), 9: (3, 2, 1),
        11: (11, 1, 0), 13: (13, 1, 0), 16: (2, 4, 3), 17: (17, 1, 0), 19: (19, 1, 0)
    }[order]
    digits = [[(x // prime**i) % prime for i in range(degree)] for x in range(order)]
    def encode(coefficients):
        return sum((c % prime) * prime**i for i, c in enumerate(coefficients))
    def multiply(left, right):
        coefficients = [0] * (2 * degree - 1)
        for i, x in enumerate(digits[left]):
            for j, y in enumerate(digits[right]):
                coefficients[i+j] += x*y
        for i in range(len(coefficients)-1, degree-1, -1):
            for j, c in enumerate(digits[low_terms]):
                coefficients[i-degree+j] -= coefficients[i]*c
        return encode(coefficients[:degree])
    add = [[encode([u+v for u,v in zip(x,y)]) for y in digits] for x in digits]
    mul = [[multiply(x,y) for y in range(order)] for x in range(order)]
    negative = [row.index(0) for row in add]
    inverse = [0] + [row.index(1) for row in mul[1:]]
    return add, mul, negative, inverse

def build_hexagon(order):
    add, mul, negative, inverse = field_tables(order)
    def normalize(vector):
        scale = mul[inverse[next(x for x in vector if x)]]
        return tuple(scale[x] for x in vector)
    def add_multiple(left, scalar, right):
        scale = mul[scalar]
        return tuple(add[x][scale[y]] for x,y in zip(left,right))
    def dot(u, v):
        s = 0
        for x, y in zip(u, v):
            s = add[s][mul[x][y]]
        return s
    def is_null(point):
        a,b,c,d,e,f,g = point
        return add[add[mul[a][a]][mul[b][e]]][add[mul[c][f]][mul[d][g]]] == 0
    points = [
        (0,)*pv + (1,) + tl
        for pv in range(7)
        for tl in itertools.product(range(order), repeat=6-pv)
        if is_null((0,)*pv + (1,) + tl)
    ]
    point_id = {p: i for i, p in enumerate(points)}
    def directions(point):
        a,b,c,d,e,f,g = point
        A,B,C,D,E,F,G = [negative[x] for x in point]
        rows = [
            [a,0,0,0,b,c,d], [B,a,0,0,0,g,F], [C,0,a,0,G,0,e],
            [D,0,0,a,f,E,0], [e,0,D,c,A,0,0], [f,d,0,B,0,A,0],
            [g,C,b,0,0,0,A], [a,e,f,g,0,0,0],
            [int(j == point.index(1)) for j in range(7)]
        ]
        pivots = []
        for j in range(7):
            h = len(pivots)
            source = next((k for k in range(h,len(rows)) if rows[k][j]), None)
            if source is None: continue
            rows[h], rows[source] = rows[source], rows[h]
            scale = mul[inverse[rows[h][j]]]
            rows[h] = tuple(scale[x] for x in rows[h])
            for k, row in enumerate(rows):
                if k != h and row[j]:
                    rows[k] = add_multiple(row, negative[row[j]], rows[h])
            pivots.append(j)
        basis = []
        for free in range(7):
            if free in pivots: continue
            vector = [0]*7
            vector[free] = 1
            for k, col in enumerate(pivots):
                vector[col] = negative[rows[k][free]]
            basis.append(vector)
        first, second = basis
        yield second
        for t in range(order):
            yield add_multiple(first, t, second)
    lines = []
    for i, point in enumerate(points):
        for direction in directions(point):
            j = point_id[normalize(direction)]
            if j < i: continue
            line = [j]
            for t in range(order):
                j = point_id[normalize(add_multiple(point, t, direction))]
                if j < i: break
                line.append(j)
            else:
                lines.append(tuple(sorted(line)))
    lines.sort()
    pt_lines = [[] for _ in range(len(points))]
    for lid, lpts in enumerate(lines):
        for p in lpts:
            pt_lines[p].append(lid)
    return points, lines, pt_lines, dot


def encode_sparse6_general(n, edges_by_v):
    """Canonical sparse6 encoder supporting all n >= 2 (both < 258048 and >= 258048)."""
    width = max(1, (n - 1).bit_length())
    output = bytearray(b":")
    if n < 63:
        output.append(63 + n)
    elif n < 258048:
        output.append(126)
        output.extend(63 + ((n >> shift) & 63) for shift in (12, 6, 0))
    else:
        output.extend((126, 126))
        output.extend(63 + ((n >> shift) & 63) for shift in (30, 24, 18, 12, 6, 0))
    buffer = 0
    size = 0
    def write(value):
        nonlocal buffer, size
        buffer = (buffer << (width + 1)) | value
        size += width + 1
        while size >= 6:
            size -= 6
            output.append(63 + (buffer >> size))
            buffer &= (1 << size) - 1
    last = 0
    for v in range(n):
        nbrs_lt = [u for u in edges_by_v[v] if u < v]
        if not nbrs_lt:
            continue
        if v > last + 1:
            write((1 << width) | v)
            last = v
        for u in nbrs_lt:
            write(((v > last) << width) | u)
            last = v
    if size:
        padding = 6 - size
        output.append(63 + (buffer << padding) + (1 << padding) - 1)
    output.append(10)
    return bytes(output)



def incidence_graph(order):
    """Point-line incidence graph of H(order): points 0..m-1, then lines."""
    points, lines, pt_lines, _ = build_hexagon(order)
    m = len(points)
    adj = [[] for _ in range(m + len(lines))]
    for x in range(m):
        for l in pt_lines[x]:
            adj[x].append(m + l)
            adj[m + l].append(x)
    return [sorted(r) for r in adj]



REMOVED = [0, 121, 160941, 160952, 162360, 162371, 163669, 163691, 164978, 165011, 166287, 166331, 167596, 167651, 168971, 169026, 170291, 170335, 171611, 171644, 172931, 172953, 174251, 174262, 175670, 175681, 177156, 177157, 177158, 177159, 177160, 177161, 177162, 177163, 177164, 177165, 177166, 177167, 178608, 178609, 178610, 178611, 178612, 178613, 178614, 178615, 178616, 178617, 178618, 178619, 352717, 352849, 352981, 353113, 353641, 353773, 353905, 354037, 354169]
NEW = [(1441, 2761), (4081, 10681), (5401, 12001), (6721, 13321), (8041, 9361), (14764, 87968), (29407, 44050), (73336, 117254), (58693, 146540), (102611, 131897), (16083, 48007), (63969, 111855), (143779, 32045), (79931, 95893), (127817, 159741), (17503, 89398), (86668, 123920), (34764, 69407), (52146, 106659), (141302, 158563), (18723, 37325), (78611, 115815), (138499, 55927), (60009, 119897), (97213, 157101), (20121, 40121), (85359, 135945), (90707, 65359), (110707, 45480), (130586, 155945), (21363, 70569), (77291, 42605), (49327, 154461), (98533, 126497), (105255, 133219), (46789, 139993), (150588, 93325), (72025, 104041), (25478, 82741), (36073, 129277), (24003, 57247), (66609, 142459), (33365, 151821), (75971, 109215), (99853, 118577), (53455, 61432), (30837, 122611), (145229, 114634), (84050, 22860), (92016, 153206), (26643, 149181), (125177, 113175), (50647, 62649), (38645, 137179), (74651, 101173), (68098, 41430), (121302, 94634), (28096, 107968), (54764, 147970), (81432, 134636), (5478, 13453), (8217, 1551), (4169, 2860), (6787, 9526), (10835, 12144), (45367, 20043), (130457, 155781), (135859, 39965), (65289, 110535), (85211, 90613), (56073, 157254), (60123, 119993), (78693, 18812), (37503, 115943), (97373, 138563), (36005, 139819), (93253, 82571), (51967, 86531), (89293, 158421), (123857, 34685), (17403, 69249), (106575, 141139), (21430, 126659), (77384, 105350), (98682, 70716), (42739, 154636), (49407, 133327), (107895, 67929), (150501, 71889), (25323, 46687), (103935, 129137), (112016, 143920), (80002, 127968), (16194, 48098), (96064, 32146), (64050, 159872), (83891, 30725), (24169, 33455), (109277, 57382), (76075, 66789), (81251, 94573), (41285, 121217), (91933, 114495), (153141, 22683), (145099, 61329), (53287, 122537), (131778, 29284), (87852, 117136), (101300, 26787), (113325, 50716), (149279, 38812), (62741, 74766), (125350, 137254), (14642, 58568), (43926, 146420), (73210, 102494), (27963, 147861), (54607, 134539), (118684, 99991), (142611, 151897), (160930, 160963), (160974, 161029), (160985, 161040), (160996, 161018), (161007, 177144), (162261, 162338), (162272, 162305), (162294, 177133), (162283, 162316), (162327, 162349), (163592, 163658), (163603, 163680), (163636, 177078), (163614, 163647), (163625, 163702), (164923, 164989), (164934, 165033), (164945, 165022), (164956, 164967), (165000, 177100), (170247, 170269), (170313, 170357), (170346, 170302), (170258, 177056), (170280, 170324), (171578, 171688), (171622, 171633), (171600, 171666), (171589, 177067), (171655, 171677), (172909, 173019), (172920, 172942), (177089, 173008), (172964, 172997), (172975, 172986), (174240, 174350), (174284, 174273), (174317, 174339), (174328, 174295), (174306, 177034), (175571, 177023), (175582, 175648), (175593, 175604), (175615, 175659), (175626, 175637), (177169, 177217), (177181, 177277), (177193, 177253), (177205, 177241), (177229, 177265), (178740, 178872), (179004, 179928), (179136, 179400), (179268, 179532), (179664, 179796), (177311, 177455), (177599, 177887), (177743, 178031), (178319, 178607), (178175, 178463), (178784, 179156), (178952, 179660), (179120, 179696), (179492, 179864), (179324, 180032), (177351, 178047), (177543, 178299), (177603, 177855), (177795, 178359), (178107, 178551), (178822, 179650), (178894, 179446), (179374, 179926), (179098, 179998), (179170, 179722), (177376, 177844), (177760, 177676), (178144, 177460), (178060, 178228), (178444, 178528), (178977, 179433), (179385, 179793), (179025, 179613), (179841, 179205), (178797, 180021), (177530, 177890), (177770, 178370), (177410, 178010), (177650, 178490), (178130, 178250), (178633, 178657), (178621, 178729), (178681, 178669), (178693, 178717), (178645, 178705), (177370, 178474), (177646, 177994), (177718, 177442), (177922, 178270), (178198, 178546), (178770, 178926), (177668, 177872), (178412, 177332), (177704, 178208), (178244, 178040), (177500, 178580), (179559, 179307), (179582, 179342), (179462, 179222), (178862, 179102), (178982, 179942), (179702, 179822), (177345, 177573), (177933, 178341), (178161, 177753), (177525, 178569), (177981, 178389), (179195, 179339), (178907, 178763), (179627, 180059), (179483, 179915), (179051, 179771), (177389, 353245), (177809, 178421), (177905, 353245), (178097, 177485), (178325, 178001), (177581, 178517), (178828, 179128), (178912, 179512), (179680, 179980), (179212, 179296), (179596, 179896), (177552, 177288), (177684, 178344), (177948, 178212), (177816, 177420), (178080, 178476), (178937, 179033), (178841, 179873), (179357, 179777), (179261, 179969), (179453, 179549), (179751, 179055), (179811, 179247), (178803, 180003), (178995, 179499), (177619, 177727), (177966, 178278), (178075, 177403), (178399, 353509), (178507, 177835), (178855, 179959), (179635, 179527), (179071, 178963), (179179, 179287), (179743, 179851), (177318, 177474), (178122, 178434), (177786, 353377), (177630, 353377), (177942, 178590), (179238, 179394), (179082, 179730), (179886, 179418), (179574, 180042), (177511, 178291), (178183, 353509)]


def main():
    q = 11
    adj = [set(row) for row in incidence_graph(q)]
    removed = set(REMOVED)
    assert len(removed) == len(REMOVED)
    for v in removed:
        for u in list(adj[v]):
            adj[u].discard(v)
        adj[v] = set()
    for a, b in NEW:
        assert a not in removed and b not in removed and a != b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    ids = {}
    for v in range(len(adj)):
        if v not in removed:
            ids[v] = len(ids)
    rows = [sorted(ids[u] for u in adj[v]) for v in range(len(adj)) if v not in removed]
    assert len(rows) == 354253 and all(len(r) == 12 for r in rows)
    sys.stdout.buffer.write(encode_sparse6_general(len(rows), rows))


if __name__ == "__main__":
    main()
