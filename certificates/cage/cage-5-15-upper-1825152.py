"""Generate a (5, 15)-graph on 1825152 vertices: a voltage lift over SL(2, 97) of the 2-vertex base graph with a loop at each vertex and three parallel edges. After the graph, one automorphism per line, for the cage checker's automorphisms option."""
import sys
from collections import deque


def encode_sparse6(n, adj):
    """sparse6 encoding of a graph on n >= 2 vertices given by sorted adjacency lists."""
    width = max(1, (n - 1).bit_length())
    out = bytearray(b":")
    if n < 63:
        out.append(63 + n)
    elif n < 258048:
        out.append(126)
        out.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        out.extend((126, 126))
        out.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    buf = 0
    size = 0

    def write(value):
        nonlocal buf, size
        buf = (buf << (width + 1)) | value
        size += width + 1
        while size >= 6:
            size -= 6
            out.append(63 + (buf >> size))
            buf &= (1 << size) - 1

    last = 0
    for v in range(n):
        lower = [u for u in adj[v] if u < v]
        if not lower:
            continue
        if v > last + 1:
            write((1 << width) | v)
            last = v
        for u in lower:
            write(((v > last) << width) | u)
            last = v
    if size:
        pad = 6 - size
        out.append(63 + (buf << pad) + (1 << pad) - 1)
    out.append(10)
    return bytes(out)


def main():
    p = 97
    base = 'loops5'  # 'loops5': a loop pair at each of 2 vertices and 3 parallel edges; 'dipole5': 5 parallel edges
    kron = 0  # 1: bipartite double cover (each edge also flips a parity bit)
    volts = [[28, 82, 60, 6], [69, 31, 51, 89], [78, 22, 82, 2], [55, 54, 61, 7]]  # matrices [a, b, c, d] = ((a, b), (c, d)) mod p, det 1
    for a, b, c, d in volts:
        assert (a * d - b * c) % p == 1

    def mul(x, y):
        return ((x[0] * y[0] + x[1] * y[2]) % p, (x[0] * y[1] + x[1] * y[3]) % p,
                (x[2] * y[0] + x[3] * y[2]) % p, (x[2] * y[1] + x[3] * y[3]) % p)

    def inv(x):
        return (x[3], -x[1] % p, -x[2] % p, x[0])

    one = (1, 0, 0, 1)
    vs = [tuple(v) for v in volts]
    if base == 'loops5':
        edges = [(0, 0, vs[0]), (1, 1, vs[1]), (0, 1, one), (0, 1, vs[2]), (0, 1, vs[3])]
    else:
        edges = [(0, 1, one)] + [(0, 1, v) for v in vs]
    # darts (from fibre, to fibre, voltage): each edge in both directions
    darts = [(u, w, g) for u, w, g in edges] + [(w, u, inv(g)) for u, w, g in edges]
    start = (0, one, 0)
    index = {start: 0}
    verts = [start]
    adj = [[]]
    queue = deque([0])
    while queue:
        i = queue.popleft()
        x, g, e = verts[i]
        for u, w, h in darts:
            if u != x:
                continue
            y = (w, mul(g, h), (e + 1) % 2 if kron else 0)
            j = index.get(y)
            if j is None:
                j = len(verts)
                index[y] = j
                verts.append(y)
                adj.append([])
                queue.append(j)
            adj[i].append(j)
    adj = [sorted(row) for row in adj]
    assert len(adj) == 1825152
    out = sys.stdout.buffer
    out.write(encode_sparse6(len(adj), adj))
    # Automorphisms, one per line after the graph: left multiplication by each voltage, (x, g, e) -> (x, h g, e).
    # The voltages generate SL(2, p), which acts transitively on each of the two fibres.
    del adj
    for h in vs:
        out.write((" ".join(str(index[(x, mul(h, g), e)]) for x, g, e in verts) + "\n").encode())


if __name__ == "__main__":
    main()
