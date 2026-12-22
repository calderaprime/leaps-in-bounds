#!/usr/bin/env python3
"""An 8-regular graph of girth 14 on 8257536 = 126 * 65536 vertices: a regular cover of a graph on 126 vertices.

The base graph B has 126 vertices and 504 edges; it is the orbit of the edge {0, T[0]} under the three permutations A, B, T
of its vertices (they generate a group of order 7056, B is vertex transitive of girth 6).  The group M of order 65536 is a
2-group, given by the permutations GENERATORS of NPOINTS points; the elements of M are numbered in the order in which a
breadth-first search from the identity meets them, multiplying by the generators on the right (products are read from left
to right: x * g means x first, then g).  Take the spanning tree of B found by a breadth-first search from vertex 0 that
looks at the neighbours of a vertex in increasing order.  The 379 edges {v, w}, v < w, outside the tree, listed in
increasing order, have the voltages VOLTAGES (element numbers of M); the voltage of a tree edge is 1 and the voltage of
the edge from w to v is the inverse of that from v to w.

Vertices: the pairs (v, x), v a vertex of B and x in M, numbered v * 65536 + x.  Edges: (v, x) -- (w, x * y(v, w)) for every
edge {v, w} of B.  The graph is 8-regular, and the map (v, x) -> v is a covering of B.

Automorphisms: for each of the permutations a = A, B, T of B, the lift of a to the cover that sends the vertex (0, 1) to
(V0, X0) (see LIFTS).  It has the form (v, x) -> (a(v), f(x) * w(v)): the map f is found from f(1) = X0 and the rule
f(x * y) = f(x) * c(y), where c(y) is the voltage of the closed walk a(L), L the closed walk at 0 made of the tree path
to v, the edge {v, w} with voltage y and the tree path back from w, and w(v) is the voltage of the walk a(tree path 0 -> v).
The three lifts act transitively on the vertices.  Output: the sparse6 line, then these three vertex permutations.

How it was found: the graph is the top of a tower of covers of B by elementary abelian 2-groups of orders 2^6, 2^6 and
2^4 (the first two from irreducible modules of the symmetry group of B, the last from invariant characters); M is the
group of covering transformations of the whole tower."""
import sys

import numpy as np

CHUNK = 1 << 14
ORDER = 65536
NPOINTS = 62
# the vertex permutations A, B, T of the base graph (images of 0, 1, ..., 125)
A = (
    0, 1, 3, 5, 6, 10, 11, 12, 13, 4, 18, 19, 2, 20, 21, 22, 9, 8, 7, 26, 30,
    31, 56, 32, 33, 34, 16, 14, 17, 35, 40, 95, 43, 36, 44, 39, 45, 67, 24, 113, 28, 29,
    25, 42, 23, 74, 15, 46, 54, 48, 58, 52, 55, 51, 60, 59, 68, 53, 62, 63, 50, 27, 49,
    57, 90, 79, 64, 77, 75, 76, 41, 78, 66, 61, 80, 47, 37, 71, 69, 107, 38, 81, 82, 84,
    85, 87, 88, 89, 83, 86, 91, 92, 119, 97, 65, 73, 94, 115, 98, 99, 101, 102, 104, 105, 106,
    100, 103, 108, 122, 93, 109, 111, 112, 114, 70, 116, 125, 117, 118, 72, 120, 121, 96, 123, 124, 110,
)
B = (
    0, 2, 1, 7, 8, 10, 14, 3, 4, 15, 5, 23, 18, 24, 6, 9, 57, 25, 12, 36, 68,
    69, 34, 11, 13, 17, 37, 38, 67, 39, 31, 30, 59, 55, 22, 114, 19, 26, 27, 29, 63, 70,
    74, 95, 78, 47, 73, 45, 48, 49, 50, 71, 56, 61, 54, 33, 52, 16, 58, 32, 60, 53, 62,
    40, 66, 94, 64, 28, 20, 21, 41, 51, 91, 46, 42, 76, 75, 80, 44, 108, 77, 81, 83, 82,
    86, 87, 84, 85, 89, 88, 92, 72, 90, 109, 65, 43, 107, 116, 98, 100, 99, 103, 104, 101, 102,
    106, 105, 96, 79, 93, 115, 111, 113, 112, 35, 110, 97, 117, 119, 118, 120, 122, 121, 123, 125, 124,
)
T = (
    1, 0, 4, 9, 2, 16, 12, 11, 116, 3, 26, 7, 6, 115, 83, 29, 5, 125, 19, 18, 97,
    88, 41, 65, 64, 108, 10, 84, 110, 15, 93, 86, 94, 66, 107, 46, 72, 103, 90, 47, 109, 22,
    122, 96, 79, 119, 35, 39, 57, 53, 55, 62, 58, 49, 63, 50, 70, 48, 52, 60, 59, 85, 51,
    54, 24, 23, 33, 106, 114, 100, 56, 102, 36, 87, 92, 113, 105, 104, 101, 44, 91, 124, 123, 14,
    27, 61, 31, 73, 21, 95, 38, 80, 74, 30, 32, 89, 43, 20, 121, 120, 69, 78, 71, 37, 77,
    76, 67, 34, 25, 40, 28, 118, 117, 75, 68, 13, 8, 112, 111, 45, 99, 98, 42, 82, 81, 17,
)
# the generators of M, as permutations of NPOINTS points (images of 0, 1, ...)
GENERATORS = (
    (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 26, 23, 24, 16, 17, 18, 19, 20, 21, 12, 14,
     15, 25, 13, 27, 29, 43, 31, 41, 42, 32, 35, 37, 33, 38, 34, 28, 30, 40, 36, 39, 44, 45, 52, 53,
     48, 49, 50, 51, 46, 47, 59, 60, 56, 57, 58, 54, 55, 61),
    (1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11, 23, 24, 22, 26, 18, 19, 16, 17, 25, 27, 14, 12,
     13, 20, 15, 21, 41, 31, 43, 29, 37, 38, 36, 42, 34, 32, 33, 40, 39, 28, 35, 30, 44, 45, 48, 51,
     52, 47, 46, 53, 50, 49, 56, 57, 59, 60, 54, 58, 61, 55),
    (0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11, 13, 22, 24, 14, 20, 16, 19, 21, 27, 25, 26, 15,
     23, 18, 12, 17, 29, 28, 40, 41, 33, 32, 35, 34, 42, 38, 37, 43, 30, 31, 36, 39, 44, 45, 55, 54,
     57, 58, 61, 56, 60, 59, 53, 52, 49, 50, 51, 47, 46, 48),
    (0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11, 20, 16, 19, 21, 13, 22, 24, 14, 12, 15, 17, 25,
     18, 23, 27, 26, 37, 38, 32, 42, 30, 40, 43, 39, 41, 28, 29, 35, 33, 36, 31, 34, 44, 45, 55, 59,
     57, 56, 61, 58, 60, 54, 47, 52, 51, 50, 49, 53, 46, 48),
    (0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11, 22, 13, 14, 24, 27, 17, 18, 25, 20, 21, 12, 23,
     15, 19, 26, 16, 28, 39, 30, 40, 36, 33, 37, 35, 32, 34, 38, 29, 31, 41, 42, 43, 44, 45, 59, 55,
     56, 57, 58, 61, 54, 60, 46, 53, 50, 51, 48, 52, 47, 49),
    (0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 11, 10, 26, 22, 15, 14, 20, 27, 19, 18, 16, 25, 13, 24,
     23, 21, 12, 17, 31, 30, 29, 28, 38, 34, 33, 36, 35, 42, 32, 41, 43, 39, 37, 40, 45, 44, 50, 49,
     46, 53, 52, 47, 48, 51, 56, 57, 59, 60, 54, 58, 61, 55),
    (1, 0, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11, 25, 21, 17, 16, 15, 14, 26, 22, 23, 13, 19, 20,
     27, 12, 18, 24, 37, 35, 36, 42, 30, 31, 28, 39, 41, 43, 29, 38, 33, 32, 40, 34, 45, 44, 52, 47,
     50, 49, 48, 51, 46, 53, 59, 55, 58, 57, 56, 54, 60, 61),
    (1, 0, 3, 2, 4, 5, 6, 7, 9, 8, 10, 11, 27, 20, 21, 25, 12, 13, 14, 15, 26, 23, 16, 18,
     19, 24, 17, 22, 37, 35, 36, 42, 41, 40, 43, 29, 30, 28, 39, 38, 33, 32, 31, 34, 45, 44, 52, 47,
     48, 51, 50, 49, 46, 53, 54, 60, 58, 57, 56, 59, 55, 61),
    (1, 0, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11, 13, 22, 24, 14, 17, 27, 25, 18, 16, 19, 26, 15,
     23, 21, 12, 20, 43, 29, 30, 40, 32, 42, 37, 35, 36, 34, 38, 39, 31, 41, 33, 28, 44, 45, 55, 54,
     61, 56, 57, 58, 60, 59, 53, 52, 51, 48, 49, 47, 46, 50),
    (0, 1, 3, 2, 5, 4, 7, 6, 9, 8, 10, 11, 26, 12, 15, 23, 20, 16, 19, 21, 27, 25, 13, 24,
     14, 18, 22, 17, 43, 29, 30, 40, 32, 42, 37, 35, 36, 34, 38, 39, 31, 41, 33, 28, 44, 45, 60, 59,
     57, 58, 61, 56, 55, 54, 47, 46, 49, 50, 51, 53, 52, 48),
    (1, 0, 3, 2, 5, 4, 6, 7, 8, 9, 11, 10, 18, 19, 27, 20, 14, 15, 22, 26, 24, 12, 21, 16,
     17, 13, 25, 23, 35, 34, 33, 36, 40, 30, 29, 28, 31, 39, 43, 37, 32, 42, 41, 38, 45, 44, 47, 46,
     49, 48, 51, 50, 53, 52, 55, 54, 61, 58, 57, 60, 59, 56),
    (1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11, 26, 22, 24, 23, 17, 16, 19, 18, 27, 25, 13, 15,
     14, 21, 12, 20, 39, 28, 31, 41, 33, 36, 35, 37, 42, 38, 34, 43, 30, 40, 32, 29, 44, 45, 53, 46,
     51, 48, 49, 50, 47, 52, 60, 54, 57, 58, 61, 55, 59, 56),
    (0, 1, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 18, 25, 16, 20, 14, 24, 12, 26, 15, 22, 21, 27,
     17, 13, 19, 23, 35, 37, 33, 32, 31, 30, 39, 28, 40, 29, 43, 34, 36, 42, 41, 38, 45, 44, 55, 59,
     57, 56, 61, 58, 60, 54, 53, 46, 49, 48, 51, 47, 52, 50),
)
# the voltages of the 379 edges outside the tree: numbers of elements of M
VOLTAGES = (
    64186, 31151, 54518, 1436, 17709, 9761, 34185, 63989, 6906, 63958, 36528, 28086, 13639, 44283, 32001, 4319,
    10894, 27287, 37016, 9022, 61514, 27782, 47955, 51040, 31730, 40145, 24558, 42343, 52813, 30342, 37825, 3,
    33966, 5132, 7719, 36769, 13401, 46045, 10, 61158, 47868, 26840, 17908, 24202, 39332, 61103, 20847, 22094,
    45995, 13795, 2931, 1865, 4102, 60687, 12891, 18224, 28588, 42583, 13337, 49917, 3339, 11140, 52235, 22301,
    27555, 30284, 45499, 12880, 62674, 13486, 12612, 22709, 21720, 44513, 47746, 15695, 37099, 57794, 52005, 15477,
    6, 18459, 19409, 8177, 3497, 64049, 28183, 24507, 15980, 56458, 10460, 12, 29328, 28129, 60359, 56605,
    7811, 19720, 53094, 63729, 24051, 53815, 33604, 33495, 9078, 40129, 29353, 12035, 26062, 8634, 31717, 24834,
    52502, 65005, 23908, 16544, 63330, 29378, 29287, 64030, 8527, 1179, 42255, 3774, 54068, 7, 62683, 38784,
    47258, 46503, 35165, 59048, 61077, 30514, 14522, 63132, 18745, 24915, 16829, 52153, 40583, 23711, 14821, 3730,
    9290, 58190, 34074, 34759, 15355, 43728, 52533, 41598, 38252, 57323, 52996, 55324, 36153, 32992, 32181, 46333,
    60304, 51262, 51059, 8, 50123, 36221, 17685, 56513, 42204, 5343, 18812, 149, 45812, 64163, 32306, 63256,
    46988, 18162, 23006, 47353, 37910, 1374, 64087, 4580, 27244, 65123, 21122, 8352, 53556, 12000, 56908, 44340,
    43049, 32240, 37545, 36437, 26019, 611, 32739, 13983, 60709, 30032, 10082, 19487, 58691, 42450, 39213, 39546,
    50465, 45770, 55708, 39434, 33879, 44818, 48079, 32163, 38722, 5844, 39106, 32308, 29539, 21775, 62324, 60508,
    9046, 17232, 4567, 63104, 25428, 27774, 49885, 11, 35610, 34477, 28717, 17802, 34043, 59639, 4565, 26728,
    6372, 7024, 18098, 3155, 6356, 25623, 41114, 31386, 45656, 26571, 40956, 2, 4292, 24355, 14195, 37179,
    63559, 44026, 27048, 25089, 29402, 270, 16790, 18330, 55463, 36136, 29856, 44224, 12050, 48518, 62422, 38454,
    64619, 57520, 50938, 41700, 27840, 20641, 57636, 30575, 29584, 18984, 12022, 9820, 41716, 55232, 54294, 58270,
    50301, 9, 36361, 41216, 42220, 9429, 62486, 22986, 31152, 1107, 49854, 19605, 17729, 22144, 13801, 38772,
    30077, 15098, 12638, 60392, 5125, 36770, 10917, 27487, 13366, 7832, 5253, 5, 17311, 20239, 52767, 41615,
    40549, 5833, 37820, 22791, 44657, 24645, 31135, 18695, 51546, 38431, 40729, 11651, 29276, 1886, 46946, 14618,
    31372, 17136, 1, 1518, 20456, 55938, 60712, 55741, 5185, 34653, 49880, 54676, 6796, 21535, 4, 63621,
    55311, 63796, 30238, 36918, 61933, 6707, 58969, 16664, 16441, 51377, 6691, 65501, 47407, 24336, 31600, 25198,
    45233, 54871, 8318, 60261, 17998, 3853, 43676, 27909, 63825, 13, 56524,
)
# the lifts of A, B, T send the vertex 0 = (0, 1) to (V0, X0): numbers of base vertex and of element of M
LIFTS = ((0, 0), (0, 0), (1, 0))
N = ORDER


def encode_header(n):
    head = bytearray(b":")
    if n < 63:
        head.append(63 + n)
    elif n < 258048:
        head.append(126)
        head.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    return bytes(head)


def write_sparse6(table, out):
    """sparse6 of the graph with the neighbour table `table` (one row per vertex), written vertex by vertex."""
    n, k = table.shape
    width = max(1, (n - 1).bit_length())
    out.write(encode_header(n))
    top = 1 << width
    shifts = np.arange(width, -1, -1, dtype=np.int64)
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.int64)
    carry = np.zeros(0, dtype=np.uint8)
    last = edges = 0
    for v0 in range(0, n, CHUNK):
        v = np.arange(v0, min(n, v0 + CHUNK), dtype=np.int64)
        nb = np.sort(table[v0:v0 + CHUNK].astype(np.int64), axis=1)
        assert np.all(nb[:, 1:] != nb[:, :-1]) and np.all(nb != v[:, None]), "not a simple graph"
        lower = nb < v[:, None]
        has = lower.any(axis=1)
        vs, nb, lower = v[has], nb[has], lower[has]
        edges += int(lower.sum())
        if not len(vs):
            continue
        prev = np.concatenate([[last], vs[:-1]])
        jump = vs > prev + 1
        rec = np.full((len(vs), k + 1), -1, dtype=np.int64)
        rec[jump, 0] = top | vs[jump]
        rec[:, 1:] = np.where(lower, nb, -1)
        rec[~jump, 1] |= top
        last = int(vs[-1])
        rec = rec.ravel()
        rec = rec[rec >= 0]
        bits = np.concatenate([carry, ((rec[:, None] >> shifts) & 1).astype(np.uint8).ravel()])
        whole = len(bits) // 6 * 6
        out.write(((bits[:whole].reshape(-1, 6) * weights).sum(axis=1) + 63).astype(np.uint8).tobytes())
        carry = bits[whole:]
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), dtype=np.uint8)])
        out.write(bytes([63 + int((bits * weights).sum())]))
    out.write(b"\n")
    return edges


def base_graph():
    """The sorted neighbour lists of B, the tree edges, the edges (v < w) outside the breadth-first spanning tree, and the
    parent of each vertex in the tree."""
    start = tuple(sorted((0, T[0])))
    edges = [start]
    seen = {start}
    for e in edges:                                   # the list grows while it is read: orbit of the first edge
        for p in (A, B, T):
            f = tuple(sorted((p[e[0]], p[e[1]])))
            if f not in seen:
                seen.add(f)
                edges.append(f)
    assert len(edges) == 504
    nbrs = [sorted([w for v, w in edges if v == u] + [v for v, w in edges if w == u]) for u in range(126)]
    assert all(len(r) == 8 for r in nbrs)
    parent = [-1] * 126
    parent[0] = 0
    queue = [0]
    for v in queue:
        for w in nbrs[v]:
            if parent[w] < 0:
                parent[w] = v
                queue.append(w)
    assert len(queue) == 126
    tree = {(min(v, parent[v]), max(v, parent[v])) for v in range(1, 126)}
    return nbrs, tree, [e for e in sorted(edges) if e not in tree], parent


def group():
    """The elements of M as permutations of NPOINTS points, in breadth-first order, and the right multiplications."""
    gens = [np.array(g, dtype=np.uint8) for g in GENERATORS]
    one = np.arange(NPOINTS, dtype=np.uint8)
    elements, index = [one], {one.tobytes(): 0}
    parent, via = [-1], [-1]
    right = [[] for _ in gens]                        # right[s][i] = number of elements[i] * gens[s]
    for i, x in enumerate(elements):                  # the list grows while it is read
        for s, g in enumerate(gens):
            y = g[x]
            key = y.tobytes()
            j = index.get(key)
            if j is None:
                j = index[key] = len(elements)
                elements.append(y)
                parent.append(i)
                via.append(s)
            right[s].append(j)
    assert len(elements) == N
    return np.array(elements), index, [np.array(r, dtype=np.int32) for r in right], parent, via


def cover_table(nbrs, tree, nontree, right, parent, via):
    """table[v * N + x] = the numbers of the 8 neighbours of (v, x), in the order of the sorted neighbours of v, and the
    right multiplications dart[v, w]: x -> x * y(v, w)."""
    identity = np.arange(N, dtype=np.int32)

    def right_multiplication(j):                      # x -> x * (element j)
        word = []
        while j:
            word.append(via[j])
            j = parent[j]
        perm = identity
        for s in reversed(word):
            perm = right[s][perm]
        return perm

    dart = {}
    for e, j in zip(nontree, VOLTAGES):
        perm = right_multiplication(j)
        inverse = np.empty_like(perm)
        inverse[perm] = identity
        dart[e] = perm
        dart[e[1], e[0]] = inverse
    table = np.empty((126 * N, 8), dtype=np.int32)
    for v in range(126):
        for c, w in enumerate(nbrs[v]):
            if (v, w) not in dart:                    # tree edge, voltage 1
                dart[v, w] = identity
            table[v * N:(v + 1) * N, c] = w * N + dart[v, w]
    return table, dart


def tree_path(parent_b, v):
    path = [v]
    while v:
        v = parent_b[v]
        path.append(v)
    return path[::-1]                                 # 0, ..., v


def lift(table, nbrs, dart, parent_b, parent, via, nontree, s, v_img, x_img):
    """The automorphism (v, x) -> (s(v), f(x) * w(v)) of the cover that sends (0, 1) to (v_img, x_img)."""
    identity = np.arange(N, dtype=np.int32)

    def voltage(path):                                # x -> x * (voltage of the walk)
        perm = identity
        for u, w in zip(path[:-1], path[1:]):
            perm = dart[u, w][perm]
        return perm

    c = []                                            # c[i]: the voltage of s(L) for the loop L of generator i
    for i in range(len(GENERATORS)):
        v, w = nontree[VOLTAGES.index(i + 1)]         # generator i is the element number i + 1: a voltage on its own
        c.append(voltage([s[u] for u in tree_path(parent_b, v) + tree_path(parent_b, w)[::-1]]))
    f = np.empty(N, dtype=np.int32)
    f[0] = x_img
    for j in range(1, N):                             # x_j = x_parent * g_via
        f[j] = c[via[j]][f[parent[j]]]
    image = np.empty(len(table), dtype=np.int32)
    for v in range(126):
        image[v * N:(v + 1) * N] = s[v] * N + voltage([s[u] for u in tree_path(parent_b, v)])[f]
    seen = np.zeros(len(table), dtype=bool)
    seen[image] = True
    assert seen.all(), "not a permutation"
    for v in range(126):                              # it maps every edge to an edge
        rows = slice(v * N, (v + 1) * N)
        for k, w in enumerate(nbrs[v]):
            assert np.array_equal(image[table[rows, k]], table[image[rows], nbrs[s[v]].index(s[w])]), "not an automorphism"
    return image, f


def main():
    nbrs, tree, nontree, parent_b = base_graph()
    assert len(nontree) == len(VOLTAGES) == 379
    elements, index, right, parent, via = group()
    table, dart = cover_table(nbrs, tree, nontree, right, parent, via)
    del elements, index
    out = sys.stdout.buffer
    edges = write_sparse6(table, out)
    assert 2 * edges == 8 * len(table)
    for s, (v_img, x_img) in zip((A, B, T), LIFTS):
        image, _ = lift(table, nbrs, dart, parent_b, parent, via, nontree, s, v_img, x_img)
        for a in range(0, len(image), 1 << 20):
            out.write((b"" if a == 0 else b" ") + " ".join(map(str, image[a:a + (1 << 20)].tolist())).encode())
        out.write(b"\n")
    out.flush()


if __name__ == "__main__":
    main()
