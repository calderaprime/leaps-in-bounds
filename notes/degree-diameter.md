# Degree-diameter notes

## Random Cayley graphs of metacyclic groups

Lower bounds for small orders came from a random Cayley graph of a metacyclic group: Z_m ⋊ Z_s with product (a, b)(c, e) = (a + r^b c, b + e), where r^s ≡ 1 (mod m), and a random inverse-closed connection set of size at most d. The search was a small C program. Cayley graphs are vertex-transitive, so it needs only one BFS from the identity per candidate. For each order N it picks random (m, s, r) and random connection sets. It covered d = 4 to 20 and k = 3 to 10. Each certificate's notes give the group and connection set, so the graph can be rebuilt.

**Cap of 4000 vertices.** The checker in `scripts/certificates/families/degree_diameter.py` originally ran a bitset BFS from every vertex on Python big integers, which costs roughly n³/64 word operations. On a lightly loaded machine, n = 3000 took about 8 s of CPU time and n = 4000 about 20 s. Bigger graphs fit within the 500 kB limit (sparse6 for n = 4000 and d = 20 is about 90 kB), so time was what limited them, and 4000 vertices was used as the cap. That is far below the records (up to about 10¹¹). At n = 4000, a few thousand random tries usually found a graph at once; that worked for 97 of 112 constants, and for (6,6) and (13,4) with more tries. The checker has since been sped up (see below), so the cap no longer applies.

**Constants where the search stayed below the cap**, searching downward in N from min(4000, record) with a few thousand tries per order, plus a sparser second pass:

| (d,k) | found | record |
|---|---|---|
| (4,8) | 2943 | 3243 |
| (4,9), (5,7) | 3996 | 7884, 6000 |
| (5,6) | 1554 | 2836 |
| (7,5) | 2394 | 2810 |
| (8,5) | 3955 | 5334 |
| (10,4) | 2041 | 2556 |
| (11,4) | 2500 | 3645 |
| (12,4) | 3976 | 6156 |
| (17,3) | 1140 | 2210 |
| (18,3) | 1421 | 2210 |
| (19,3) | 1500 | 2783 |
| (20,3) | 1771 | 2796 |

At order exactly 4000, 10⁶ tries failed for (4,9), (5,7), (8,5) and (12,4). For (5,6), 60000 tries at each order from 1600 to 2400 in steps of 16 found nothing. Metacyclic groups seem weak for degree 5 and diameter 6, or the search needs a better strategy than uniformly random generators. Diameter 3 with degree 17 to 20 is also well short of the records. Cartesian products of existing witnesses (degrees add and diameters add) and undirected Kautz graphs were much worse than random Cayley graphs here.

## The `cayley-metacyclic` witness format

Explicit graphs can't reach most records: a sparse6 file for a graph of millions of vertices is far over the 500 kB limit, and the all-pairs BFS in `diameter_at_most` runs k rounds over all the edges for each batch of 512 source vertices, so its work grows with n². The records at diameters 7 to 10 are almost all Cayley graphs of metacyclic groups, so `cayley-metacyclic` gives the group and the connection set instead of the edges (see certificates/README.md). A Cayley graph is vertex-transitive, so every vertex has the same eccentricity and one search from the identity settles the diameter. The edges are never built; the numbering and the group law are in certificates/README.md.

Measured on Taghiyev's 19 graphs (doi:10.5281/zenodo.24121859), with the layer sizes checked against the `layers` field of its `graphs.json` every time:

| (d,k) | order | time | peak memory |
|---|---|---|---|
| (12,7) | 2,116,115 | 0.1 s | 0.10 GB |
| (10,8) | 4,526,349 | 0.2 s | 0.11 GB |
| (8,10) | 27,061,815 | 1.0 s | 0.16 GB |
| (10,10) | 266,149,831 | 11.8 s | 0.54 GB |
| (12,10) | 1,693,378,199 | 99.0 s | 1.94 GB |
| (16,9) | 2,345,664,957 | 144.9 s | 2.45 GB |
| (13,10) | 3,792,687,274 | 233.0 s | 4.09 GB |

Resident peak from `/usr/bin/time -l`, one process per graph, so the interpreter and numpy are in the figures: 1.08 bytes a vertex at the top of the range. They come from a laptop, so read the times as indicative and the memory as the firm number. `CAYLEY_CHUNK` sets the part that isn't the per-vertex array, and it trades against numpy call overhead rather than against the work: at `1 << 22`, (13,10) took 195.9 s and 5.13 GB and (15,9) 75.7 s against 93.2 s, while groups below 300M vertices ran the same either way. It is `1 << 19` because a witness has about an hour to be checked and the memory is what decides whether a group can be searched at all. Other times, on a laptop with 16 GB: (17,9) on 3,970,800,200 vertices 414 s with about 4 GB; (20,8) 107 s; (19,8) 65 s; 2 s or less for each of Bhakar's.

**A bitset was measured rather than assumed.** It needs three of them, for the visited set and the two frontiers, and the frontier then has to be unpacked instead of found by scanning for a level, so it saves less than the array sizes suggest:

| vertices | one byte each | three bitsets |
|---|---|---|
| 19,230,227 | 0.8 s, 180 MiB | 1.3 s, 183 MiB |
| 179,451,819 | 8.1 s, 313 MiB | 12.8 s, 240 MiB |
| 266,149,831 | 11.6 s, 521 MiB | 18.8 s, 405 MiB |
| 1,693,378,199 | 95.5 s, 1853 MiB | 136.4 s, 1068 MiB |

Bits cost 1.4 to 1.6 times the time at every size, while the memory they save grows with n: nothing, a fifth, a fifth, 42%. A micro-benchmark on uniformly random indices said bits were faster, which is wrong for this search, whose images aren't uniform. The byte is kept because it is faster throughout, because storing the level in it is what removes the frontier array, and because bit arithmetic is harder to review in a checker. At the top of the range that costs about 1.8 GB, which is the trade to revisit if the limit needs raising.

**Pitfalls and limits.**

- **The group law has two conventions in circulation.** Comellas' description pages give [x, y] × [u, v] = [(x+u) mod m, (y·a^u + v) mod n], which is the one the format fixes and the one Taghiyev's deposit uses; the random search above uses the other, (a, b)(c, e) = (a + r^b c, b + e), which twists the other coordinate. Neither source warns about the other. Reading a witness under the wrong one is usually caught: for the 16 Taghiyev witnesses tried, 15 fail r^M = 1 (mod N) if the coordinates are swapped, and (12,8), which doesn't, fails the ranges allowed for r and for the elements. Multiplying on the other side is harmless, since a connection set closed under inverses makes g ↦ g⁻¹ an isomorphism between the two Cayley graphs.
- **The format only reaches records that are Cayley graphs of a semidirect product of two cyclic groups, with published parameters.** Taghiyev's deposit gives them for all 19 of its graphs: it lists half the connection set in `gens` plus, for odd degree, a self-inverse generator in `inv`. (14,10) 8,053,596,813, (15,10) 16,027,646,852 and (16,10) 29,980,608,233 are above `MAX_CAYLEY_VERTICES`, needing 8, 16 and 30 GB at a byte per element; that is a memory limit, not a limit of the format. Two records it cannot reach at all, (12,7) 2,219,399 and (16,7) 15,234,375, are Yugeswardeenoo's; Comellas' description pages don't cover those two, but the entries of his they do cover are voltage lifts over other groups rather than Cayley graphs, one "constructed as a two-copy voltage lift over the semidirect product Z11 ⋊265 Z268". A lift would need its own format. Colour refinement with one vertex fixed (see [below](#recovering-a-construction-from-an-adjacency-list)) leaves (12,7) with 739,732 classes of 3 vertices, so its vertex stabilizers have order 3; (16,7) wasn't downloaded.
- The implementation was reconciled against the explicit path: for metacyclic Cayley graphs small enough to list (1,550 to 4,100 vertices, 8 random instances in three groups), the edges were built explicitly, `diameter_at_most` gave the true diameter d, and the new search agreed, reporting eccentricity at most d but not at most d − 1.

**Converting other authors' parameter files.** Rajiv and Bhakar both write the group the other way round from the format. Rajiv has Z_m ⋊_t Z_q with (a1, b1)(a2, b2) = (a1 + t^b1 a2, b1 + b2) and the element (a, b) written as the integer a + m b. Bhakar has ⟨x, y | x^N = y^M = 1, y x y⁻¹ = x^r⟩ with x^i y^j numbered i + N j, so x^i y^j · x^a y^b = x^(i + r^j a) y^(j + b), which is the same rule with m = N, q = M, t = r. The format has [x, y][u, v] = [x + u, y r^u + v]. Reading (a, b) as τ^a σ^b and [x, y] as σ^x τ^y for the same two generators, the deposits have σ τ σ⁻¹ = τ^t and the format has σ⁻¹ τ σ = τ^r, so the conversion is

    M = q,  N = m,  r = t⁻¹ mod m,  (a, b) ↦ [b, a r^b mod m]

which is an isomorphism of groups, so the Cayley graph is the same. Check that this map respects the product on 2000 random pairs for each group, and that the search from the identity gives the same layer sizes before and after the conversion (done with two separate implementations).

- Rajiv's `gens` is the whole connection set (d elements, closed under inverses). Bhakar's `connection_set` is half of it, with the involution included once when the degree is odd, so the inverses have to be added: the inverse of (a, b) is (−t^(−b) a, −b).
- Bhakar's `verification.txt` next to each construction has the layer sizes from the identity (`profile`); they matched in all eight cases tried.
- Rajiv's JSON files (`witnesses/mc_*.json` in each deposit's `data-and-verification.zip`) of October and September 30 state the encoding in an `encoding` field; those of September 24 (zenodo.22928337) don't. For (19,5) from that deposit, the graph built from the parameters under the same encoding was compared with the deposit's adjacency list `graph_d19_k5_n222972.adj.xz`: all 222972 lines have the same neighbours.
- Bhakar's constructions are in `construction.json` files of f4t4nt/degree-diameter-graphs (commit 937a820).
- Yugeswardeenoo's parameter files (`deg*_diam*_n*.json` in his Zenodo deposits, checked by his `voltverify.c`) use Rajiv's convention too: Z_m ⋊_r Z_n with (i, j)(p, s) = (i + p r^j, j + s), the element (i, j) numbered j m + i, so the same conversion applies with q = n and t = r. Each `unit` with i = j = 0 and `kind` 0 is a generator `val` whose inverse has to be added, and `kind` 1 an involution. Every file looked at had `h: 1`, which the files' own `lift_rule` says makes the graph the Cayley graph of G itself (no lift). Layer sizes from the identity agreed under both conventions, from two separate C searches (about 9 s and 0.4 GB each at 9 × 10⁷ vertices).
- Records above `MAX_CAYLEY_VERTICES` in these files: Rajiv's (18,9) 6645271633, (19,9) 10829019852, (20,9) 16669570133, (17,10) 50125320600, (18,10) 90017766839 and (19,10) 120461699776. Bhakar's and Rajiv's parameter files also hold constructions below Yugeswardeenoo's records: Bhakar's (6,10) 1394189, (7,8) 264440, (7,10) 6641680, (8,7) 139679, (9,8) 1961370, (9,10) 89543818, (10,7) 624690, (11,9) 81961120, (13,7) 3691038 and (13,8) 36275160, and Rajiv's (14,8) 65017283.
- The deposits' and the repository's own verifiers weren't run.

## Explicit graphs from published files

Record graphs up to a few hundred thousand vertices can be given as sparse6 after converting the authors' adjacency lists or edge lists.

- **Sources.** Comellas' table (https://web.mat.upc.edu/francesc.comellas/delta-d/, files under desc_g/adjacencies/) for records up to about 7000 vertices; Yugeswardeenoo's Zenodo deposits (versions 23691325, 24064364, 24150407, 24284158, 24400414 and 24478282, CC BY 4.0, 20 graphs converted); Rajiv's Zenodo deposits (zenodo.22907863, 22928337, 23052995, 23057003 and 23788455, CC BY 4.0). Rajiv's `data-and-verification.zip` holds the graphs as edge lists (`graph_*.edges` or `.edges.xz`) or as adjacency lists with line i giving the neighbours of vertex i (`.adj` or `.adj.xz`). Graphs given only inside SageMath scripts were read as text (sparse6 strings), not run.
- **Checks used.** Maximum degree d, diameter at most k, and diameter not at most k - 1, on the original numbering. The checker is faster than the n³/64 estimate above: 6000 vertices took 63 s and 6804 vertices 37 s (before the numpy BFS below).
- **Table typos and lags.** Comellas' table sometimes has newer records than the literature data here. Some entries have typos: the (6,6) entry 8802 is a typo for 8082 (the incidence graph of H(5), 7812 vertices, plus 270 subdivision vertices; the deposited file Zenodo 23624117, deg6_diam6_n8082.txt, has 8082 lines); the (8,6) page shows 40537 where the table says 40637 and the deposit has `deg8_diam6_n40637.txt`; Gupta's (6,6) entry of September 8, 2026 is shown with order 2794, a typo whose real order is unknown. Cross-check entry-page orders against the author's own file names.
- **Raw adjacency format.** de Messieres' (5,3) 76 file is in the table's "raw adjacency list" format (first vertex of each row is adjacent to the rest), not the implicit one; read as implicit it looks 6-regular.
- **Zenodo versions.** The DOIs in `literature/sources.yml` are sometimes Zenodo's concept DOI; the files are under the version's own record id (for example 23624117 resolves to version 23691325, and 23936152 to 23936153), which is what `https://zenodo.org/api/records/<id>` returns in `id`. Each version of de Messieres' deposit holds only the graphs it adds: (7,4) 684 is in version 3 only (zenodo.23167440, `graph_7_4_n684.txt`), version 4 (zenodo.23176213) has the (5,7) graph alone, and version 5 the two (13,3) graphs; all versions are under the concept record 23113462. Yugeswardeenoo's November 27 deposit (doi:10.5281/zenodo.24593415) holds six graphs, and the last is (15,5), not (16,5) as the table legend says.
- **Size limit and renumbering.** A sparse6 file in the original numbering is often over the 500 kB limit even with xz, e.g. (12,5) 41699 from Rajiv (`graph_d12k5_n41699.edges.xz`, zenodo.23056128) is 501 kB. Renumbering the vertices in breadth-first order from vertex 0, taking neighbours in increasing order of their original number, shrinks it (to 461 kB for that graph; diameter exactly 5 checked in about 18 s). Each graph was checked on its original numbering and the renumbered sparse6 was decoded and compared with the original edge by edge. Sizes of the xz of sparse6 after renumbering:

| (d,k) | order | source | original numbering | renumbered |
|---|---|---|---|---|
| (6,7) | 20400 | Gupta, edge list on the diameter 7 entry page of Comellas' table | not measured | 109920 |
| (6,8) | 80190 | Yugeswardeenoo, zenodo.24593415 | 543292 | 419108 |
| (7,4) | 684 | de Messieres, zenodo.23167440 | not measured | 3376 |
| (12,5) | 42352 | Yugeswardeenoo, zenodo.24150407 | 528456 | 495108 |
| (14,4) | 9720 | Bhakar, f4t4nt/degree-diameter-graphs at 937a820 | not measured | 110080 |

  (12,5) 42352 is 496 kB with its YAML file, so it has little room to spare.
- The (6,8) adjacency list has its vertices in no visible order: no block size dividing 80190 makes the neighbours of a block of consecutive vertices land in common blocks. The graph is in fact a Cayley graph, apparently not of a metacyclic group (see [below](#recovering-a-construction-from-an-adjacency-list)).
- **Zenodo downloads.** Downloads of files over about 15 MB were often cut off part way, after 14 to 24 MB per attempt, and the API answered 504 for hours at a time. Resuming with an HTTP range request (`curl -C -`) and comparing the size and MD5 with the record's listing at `https://zenodo.org/api/records/<id>` got every file tried, up to 163 MB.
- Rajiv's (12,5) 38167 is below his later 41699; the (14,5) graph 61887 is a worse witness than a (13,5) graph of 88452 vertices (monotonicity in d).
- Yugeswardeenoo's (12,5) 43740 (zenodo.24894895) is 561 kB as xz of sparse6 in its own numbering and 520 to 521 kB after breadth-first renumbering from vertex 0, 1, 100 or 43739 (depth-first: 549 kB), so it doesn't fit; its neighbour lists show no block structure. Other xz settings (preset 9 extreme, and lc, lp, pb and nice_len varied) gave 521 to 522 kB. Its automorphism group has order 72, which gives a generator instead (see [below](#quotients-by-the-automorphism-group)).
- Rajiv's (15,5) 122958 (zenodo.24817972) comes with a JSON description complete enough to rebuild the graph: the base lift (a group, darts and voltages) and an invertible matrix M and vector d over GF(3) per dart, joining x to M x + t d. A stdlib generator of about 100 lines printing sparse6 reproduced its edge list exactly in 3 s. His (12,5) 42525 JSON has the same kind of data (a K_5 voltage graph over Z_35 with a matrix and vector per dart); the (16,4) 17010 JSON gives only a summary and the edge list.
- Not tried: other roots or orders for renumbering (reverse Cuthill-McKee); graphs above 45,000 vertices (Yugeswardeenoo) and the 20 graphs above 60,000 vertices (Rajiv, smallest (14,5) 61887) as files; Rajiv's August 2026 deposit zenodo.22073603 ((20,5) 450000) wasn't downloaded. The next smallest record with a file is (14,5) 95790 (zenodo.24593415), with up to 2.8 times the edges of (6,8). The (4,9) 7884, (9,5) 9020 and (14,4) 9720 graphs are valid in a C check, but the Python check of 7884 was still running after 2 minutes when stopped for time.

## Recovering a construction from an adjacency list

Many records are deposited only as adjacency lists, far over the size limit as sparse6. When the graph has a known structure, that structure can be read back off the list and written as a short witness. The check that matters is the last one in each case: the witness, rebuilt, has the same edge set as the deposited list under the vertex map that was found. Everything before it is a way to find candidates. All of this was plain Python with numpy on a laptop.

### Cayley graphs of metacyclic groups

- **Test for a regular group.** Fix one vertex and refine colours: give each vertex the rank of the row made of its colour and the sorted colours of its neighbours, until the number of colours stops growing. The ranks don't depend on the numbering. If every vertex ends with a colour of its own, then listing the vertices by colour, once with vertex 0 fixed and once with v fixed, gives the only automorphism that could take 0 to v. When that map is an automorphism for every v tried, a group acts regularly on the vertices, and the graph is its Cayley graph with vertex v as the element taking 0 to v. Refinement took 8 to 12 rounds: 2 s at 140,000 vertices, 4 minutes at 6.6 million.
- **Reading off the group.** A metacyclic group has a cyclic derived subgroup. Of six commutators of random elements, take one of largest order as τ, of order N. With M the order of the graph divided by N, an element σ of order M none of whose powers of prime index lies in ⟨τ⟩ gives a complement; r comes from σ⁻¹τσ = τ^r. Writing each vertex as σ^a τ^b, the neighbours of vertex 0 are the connection set, in the format's coordinates. Random elements were tried until one worked as σ (at most nine, in the four runs that counted them).
- **What it reached.** Yugeswardeenoo's (8,7) 139867, (7,8) 267512, (10,7) 625464, (9,8) 1961496 and (7,10) 6645690 (zenodo.24064364, 24593415 and 23691325), in under a minute to 97 minutes each, nearly all of it computing automorphisms. Also (7,9) 1336852 (zenodo.24787217): five commutators all of order 30383 = 23 · 1321, M = 44 = 4 · 11, and the first random element of order 44 worked as σ, in 23 minutes.
- **Orders with a cube.** The other graphs of zenodo.24787217 at diameters 7 to 9 have orders with a prime to the third power or more: (10,8) 4574934 = 2 · 3^3 · 7^3 · 13 · 19, (11,8) and (15,7) 9804378 = 2 · 3 · 29^3 · 67, (9,9) 13456702 = 2 · 7 · 23^3 · 79 and (12,8) 20117979 = 3^2 · 7^6 · 19. Like the orders under Idea below, these may come from groups with an elementary abelian normal subgroup, which the format can't hold. They weren't downloaded (159 to 911 MB each).
- **Where it stops.**
  - (6,8) 80190 and (6,10) 1407672 are Cayley graphs (trivial stabilizers), but the recipe found no metacyclic group. For (6,10), six commutators of order 57 gave three different subgroups of order 3, so the derived subgroup isn't cyclic and the group isn't metacyclic: the format can't hold this graph. For (6,8), 300 random elements had orders 3, 5, 6, 10, 11, 15, 22, 30 and 33 only. A Sylow 3-subgroup, of order 729, of a metacyclic group is metacyclic and so has an element of order at least 27, and no element of order even 9 turned up, so the group is probably not metacyclic; that wasn't proved.
  - (12,7) 2219399 and (13,7) 3719898 have vertex stabilizers of order 3 (refinement with one vertex fixed leaves 739,732 and 1,239,952 classes of 3). A version that also fixes a neighbour of vertex 0 gets automorphisms one by one, about 5 minutes each at 3.7 million vertices. For (13,7) it found commutators of order 9841 = 13·757, but none of four random automorphisms normalized the subgroup one of them generates, so it was stopped there.
  - (14,5) 95790 isn't regular (degrees 13 and 14), so it isn't vertex-transitive.
  - (11,7) 1211210 (zenodo.24894895): with vertex 0 fixed, refinement leaves a class of 3 among its neighbours, and with a random vertex fixed it splits the vertices into classes of different sizes than with vertex 0 fixed, so it isn't vertex-transitive and isn't a Cayley graph. With 1.2 million vertices, its edges as a generator's output would take the checker roughly two hours, judging by n² from the 167680-vertex graph below.
- **Idea.** These orders have a prime to the third power or more (3^6, 7^3, 29^3), which suggests groups with an elementary abelian normal subgroup, such as the additive group of a field. A witness format for F_p^m ⋊ Z_s, with Z_s acting by a matrix, is the next thing to try on them.

### Quotients by the automorphism group

A graph that isn't vertex-transitive can still have a large automorphism group G. Then a generator can store G and, for one vertex r_i of each orbit, its neighbours, each written as (j, x) for the vertex x·r_j, and rebuild the edges as g·r_i ~ (g x)·r_j for every g in G.

- **Finding the group.** The vertices of an orbit share every invariant, so first sort the vertices by a cheap one: the numbers of vertices at each distance from v, and of edges within each distance class and between consecutive ones, from a breadth-first search to depth 5 from every vertex (in C). Then fix a vertex b of the smallest class and refine colours as [above](#cayley-graphs-of-metacyclic-groups). If every vertex ends with a colour of its own, at most one automorphism takes b to each vertex, so trying each vertex of b's class finds b's whole orbit, and the automorphisms found are all of G, whose order is the orbit's size since b's stabilizer is trivial.
- **What it reached.** Yugeswardeenoo's (12,5) 43740 (zenodo.24894895) falls into 38 classes of the invariant, of sizes 108 to 5832, all multiples of 108. From a vertex of the class of 108, 72 of the maps were automorphisms (4 minutes in Python with numpy): a non-abelian group of order 72, with centre of order 12 and derived subgroup of order 3. It has 610 orbits, 605 of size 72 and 5 of size 36, whose vertices have stabilizers of order 2. The generator gives G by three permutations of 72 points (its left regular representation) and one line per orbit: 54.5 kB, running in 5 s, and the checker took 23 s on its output.
- **Where it stops.** With vertex 0 fixed, six random vertices gave no automorphism, as expected when 0's orbit holds at most 72 of the 43740 vertices; the classes of the invariant are what keep the search short. A graph with a trivial or small automorphism group gains nothing from this.

### Generalized hexagons with subdivided incidences

Yugeswardeenoo's (9,6) 77418, (10,6) 137234, (12,6) 364272 and (14,6) 825086 (zenodo.23691325 and 24478282) are the incidence graph of H(q), q = 8, 9, 11 and 13, with some incidences subdivided: the new vertex on an incidence is joined to its line and its point, the new vertices of a line form a clique, and further edges join new vertices of different lines. The October deposit says so for the first and for earlier versions of the others; the November files turned out to have the same form. A generator for them is the hexagon generator of `cage-10-12-upper-132860` plus the list of changes in its numbering: 60 to 326 kB, the last with its numbers in base 36 to fit.

- **Reading the changes off.** H(q) has girth 12, so the vertices in triangles are exactly the new vertices and the lines with subdivided incidences. A new vertex has one neighbour outside triangles, its point. Putting the edge from its line back and deleting the new vertices leaves a (q+1)-regular bipartite graph H'.
- **The isomorphism from the generated H(q) to H'.** Colour refinement with vertices fixed one at a time doesn't work here: fixing a vertex only splits the others by distance, and the search branched without end. What works uses the fact that two vertices at distance at most 5 are joined by a unique shortest path, so a map known on both ends is known on the path. Map a 12-cycle through a line to one in H' and close under shortest paths; the cycle alone is closed. Add a neighbour of a vertex of the cycle (any image) and a neighbour of the vertex five steps along (each candidate image tried). For q = 8 and 9 the closure is the subhexagon over GF(2) or GF(3), 126 and 728 vertices, and one more vertex outside it, again with each candidate tried, gives everything; for q = 11 and 13 it gives everything at once. 2 to 5 tries, under a minute to 13 minutes.
- **Checker time.** The diameter check of the four generators' outputs took 1, 3.5, 20 and 77 minutes, so (14,6) is over the hour allowed.

## False twins and the `hamming-lines` format

Adding a false twin of a vertex (a new vertex joined to the same neighbors) keeps the diameter if it's at least 2, and raises by one the degree of each neighbor. So a graph of degree d and diameter k, with a set of S vertices whose neighborhoods are disjoint, gives N(d+1,k) >= n + S. Sami Hani Badaoui and Sarah Ellen Mary Vaughan used this on Dharunish Yugeswardeenoo's (16,5) graph on 159744 vertices, with S = 7936, for N(17,5) >= 167680. The same trick may lift other records by one degree; it only needs a large set of vertices pairwise at distance at least 3 in the record graph.

That graph is too big for sparse6 under the size limit, but it's made of 624 copies of the Hamming graph H(4,4) whose lines are matched in pairs, each pair joined as K_{4,4}, so the `hamming-lines` format stores only the matching and the clone sources (377 kB). See certificates/README.md. The degree-diameter checker runs a numpy BFS from 512 vertices at a time, as bits of eight 64-bit words per vertex, instead of a Python big-integer BFS per vertex: the 167680-vertex graph takes about 2.5 minutes.

## Carrying witnesses over

The statements ask for maximum degree at most d and diameter at most k, so a witness for (d', k') is also one for every (d, k) with d >= d' and k >= k'. It needs no new graph: a `cayley-metacyclic` witness is copied as it is, and a generator under a new file name. The carried witness costs what its own check costs, since the checker does the same work on it. This matters only where a constant's own certificates lag far behind its neighbours', and the best carried witness is often well under half the record. Where Bhakar's `construction.json` files (see [above](#the-cayley-metacyclic-witness-format)) have a below-record graph for the constant itself, it does much better than carrying over (about 99% of the record for (6,10), (13,7) and (13,8)).

## Exact line search over one generator's translation

The `cayley-metacyclic` records submitted by calderaprime (Claude Code agents) came from a local search over the connection set of Z_M ⋉ Z_N, [x, y][u, v] = [x + u, y r^u + v], rather than independent random tries. In any word in the generators, the Z_N part is affine in the translation y_j of one chosen generator j. So with the Z_M parts and the other translations fixed, one pass over the words counts, for every one of the N values of y_j at once, how many group elements stay beyond distance k: an exact "line" through the search space. The search moves to the best value on the line and repeats with another generator. Details that mattered:

- **Words a coset at a time.** For k = 8 and 9 there are too many words to store. Words of length up to k are made from two tables of half-words (meet in the middle), one coset of Z_M at a time, so memory is set by the largest coset, and a larger M makes each line cheaper.
- **Spreading words over the cosets.** The Z_M parts of the generators are chosen (screening about 1000 random sets, then coordinate descent) so that words fall evenly into the cosets. Uneven sets leave some cosets badly covered whatever the translations are.
- **Odd degree.** One involution is needed. Taking N = P₋·P₊ with r^{M/2} ≡ −1 (mod P₋) and +1 (mod P₊) makes the only involutions [M/2, y] with y ≡ 0 (mod P₊), and one of them is used.
- **Inversion symmetry.** The ball of the other generators is closed under inverses, so coset M − c mirrors coset c and only cosets 0..M/2 need scanning (about 1.9× faster).
- **Sieve.** A first pass with part of the targets gives lower bounds on each line value's count. Only values with count 0 after that pass go on, either to the remaining targets or straight to a full breadth-first search, which stops at the first value leaving nothing beyond distance k. For k = 9 this made one exact line take a few hours on 8 threads.
- **Choosing the group.** Treating the elements beyond distance k as random gives λ = n·exp(−Moore(d,k)/n) of them, and a line of length L has about L·exp(−λ'/2) values with none, where λ' is λ times a small factor for how evenly the words spread (about 1.1 for odd degree with one involution, about 1.0 for even degree). That picks n for a given compute budget. For even degree the runs used F_p ⋊ μ_m with m an odd prime and p ≡ 1 (mod 2m). Restarting lines from random points ("hunting") found a record for one odd-degree case; for one even-degree case it found nothing in 25 tries, fewer than that estimate predicts.

Searches that found nothing, for diameter 3:
- **False twins on the newer records.** Twins can't be added to soraixy's (20,3) graph: its degree-19 vertices have only a few degree-19 neighbours. On Rajiv's (16,3) graph, CP-SAT showed the existing twin packings for degree 17 and 18 are already optimal. A wider family of "partial twins" (a copy of a vertex attached to one member of each twin class of its neighbours, which keeps diameter 3 automatically) only matched them in a few hours of CP-SAT, with the upper bound still open.
- **Deleting from lifts.** Removing a perfect matching, an edge, or a fibre from the line lifts of degree 20 breaks diameter 3 for hundreds of thousands of pairs.
- **Line lifts over GF(5).** Two agents separately found that a simple 4-regular controller graph, in which every vertex lies on a triangle and every non-adjacent pair is joined by a non-backtracking walk of length exactly 3, lifts over GF(5) (frame ports, matrices matching the pencils of lines) to a 20-regular graph of diameter 3 on 125 times as many vertices. In this family the conditions are also necessary. Counting allows at most 39 controller vertices. A SAT search with checked LRAT proofs ruled out 37 to 39, and 36 whenever a vertex lies on two triangles; no controller with 36 or more vertices was found, and the case of 36 vertices whose triangles partition the vertex set is open. Random and voltage-graph searches stall near 30.

## Upper bounds below the Moore bound: Damerell's argument in Lean

`LeapsInBounds.Proofs.DegreeDiameterDamerell` proves N(d,k) <= M(d,k) - 2 for odd d and k >= 3, one pair (d,k) at a time, by Damerell's argument (`damerell-1973`) as presented in Steller's MSc thesis (University of Delaware, 2020), chapter 5.

- **Shape of the proof.** A graph of order M - 1 is d-regular, since a vertex of smaller degree leaves out at least 1 + (d-1) + ... + (d-1)^(k-1) vertices. For odd d that's impossible: M - 1 = d(1 + (d-1) + ... + (d-1)^(k-1)) is odd, and a regular graph of odd degree has an even number of vertices. At order M every layer around every vertex is full, so the distance-i matrices are polynomials G_i(A), A is a root of (X - d)F with F = G_0 + ... + G_k, and tr(A^a) is known for a <= k. The trace of p(A), for p = (X - d)F/(X - λ), computed from the eigenvalues and from these traces, gives the multiplicity of a root λ of F. This replaces Biggs' formula through left eigenvectors and needs only Mathlib's spectral theorem. The lemmas in `DegreeDiameterMooreGraph`, `DegreeDiameterDamerellSpectral` and `DegreeDiameterDamerellFinal` don't depend on the pair.
- **Per-pair data instead of the trigonometric analysis.** Steller derives the closed form of the multiplicity (Theorem 5.6) and locates the roots of F (Lemmas 5.6 to 5.8) for all k at once. The Lean proof instead checks, for each pair:
  - the identity Φ N - d(λ² - 4(d-1))(λ - d)F' = S F by `ring`, where Φ comes from the traces and N is the denominator of Damerell's formula for the multiplicity;
  - k + 1 points at which F alternates in sign, so its k roots are simple;
  - that one of the intervals lies between consecutive integers and has both ends with square at most 4(d-1), so the root in it is irrational with λ² < 4(d-1).
- **How the data was computed.** A short sympy script did this; it isn't needed to check anything, since Lean checks the data.
  - S is the quotient of the left side by F over the rationals, with remainder zero.
  - For the points, scan the odd multiples of 1/8 in [-B, B], with B = floor(2 sqrt(d-1)) + 2, and keep the k intervals where F changes sign. Take the first interval with both ends in some [t, t+1] and squares at most 4(d-1). The points are the left ends of the intervals up to that one and the right ends from it on.
  - The script found the data, with S quadratic, for every odd d from 3 to 19 and k from 3 to 10. That suggests the identity can be proved for all k at once.
- **Pitfalls.**
  - A grid of multiples of 1/4 hits integer roots: F has the root 5 for (11,4) and -3 for (19,4).
  - `decide` evaluates the coefficient recursions (`fco`, `cf`), which aren't memoized and grow exponentially in k. They are fast up to k = 10; larger k wasn't tried.
  - Give the functions that the per-pair theorems mention the same parameter types, here `d k : ℕ` with integer coefficients cast to ℝ inside the definitions. With d an integer in some and a natural number in others, `simp only` misses rewrites hidden behind casts such as `((5 : ℕ) : ℤ)`.
  - The module elaborates in about 15 seconds, and `scripts/check_lean.lean` checks all its theorems in about a minute.
- **Where it stops.**
  - For even d the parity step fails, so the argument gives only M - 1. Order M - 1 then needs the nonexistence of graphs of defect 1 (`bannai-ito-1981`, with Kurosawa and Tsujii 1981; see Finding sources below).
  - Nothing below M - 2: published bounds below it rest on excluding graphs of defect 2 or more (`feria-puron-miller-pineda-2010`; for d = 3, `jorgensen-1992` and `miller-pineda-2009`), which this argument doesn't reach.
- **Related.** `CageCubicSeven` rules out the cubic Moore graph of diameter 3 in another way: Hoffman and Singleton's adjacency identity, with traces taken modulo 7.
- **Ideas.**
  - A proof for all k would need the general form of the multiplicity and the trigonometric location of the roots.
  - For defect 1 with even d, `trace_adj_pow` and `multiplicity_relation` may carry over to the matrix equation of Bannai-Ito and Kurosawa-Tsujii.

## Excluding defect 2 for d = 3: counting walks in Lean

`CubicJorgensen` proves that no cubic graph of diameter k >= 4 has defect 2 (`jorgensen-1992`), and `DegreeDiameterCubicJorgensen` combines it with `DegreeDiameterDamerell`, the parity of cubic graphs and a ball bound for graphs with a vertex of degree at most 2 (`DegreeDiameterCubicReduce`).

- **Counting instead of BFS layers.** From any vertex of a cubic graph there are 3·2^k - 2 non-backtracking walks of length at most k (`CubicWalks.card_nbwLE`). If every vertex is within distance k, the order is that number minus the excess Σ_w (number of walks ending at w - 1), so defect δ means every vertex has exactly δ excess walks. "x lies on one more short cycle" then reads "x has more than δ excess walks", and a vertex whose excess walks are all known is saturated: any new pair of walks with a common end contradicts it.
- **Repeats are cycles.** With walks of length at most k - 1 unique, two different walks with a common end leave the start and reach the end in different directions and close a cycle of length 2k - 1 or 2k (`cycle_of_repeat`); `rebalance` turns two walks that meet, of total length at most 2k, into such a pair.
- **What worked.** Writing each step of the paper as "this vertex is saturated by these named walks" and building the new walks by prepending, appending and reversing, with their positions recorded, rather than through cycle maps on `ZMod n`. Some published steps are only sketched; the proofs here follow the published outline but several cases were reworked.
- **Defect 4.** A proof along the same lines that excludes defect 4 for k >= 5 (`miller-pineda-2009`) also exists, built on these modules, but with its imports it is about 0.7 MB of Lean, over the 500 kB evidence limit, so it isn't here yet.

## Finding sources

- Comellas' per-diameter entry pages (nine, dated separately) hold "Former result" chains showing records beaten within a day, which the main table's one value per cell hides; the table legend is dated. Entry pages for orders above about 20,000 lag the table (updated monthly) and have no per-entry history for diameters 7 to 10; intermediate steps there come only from dated deposits (Rajiv's Zenodo papers, Yugeswardeenoo's and Taghiyev's Zenodo records, Bhakar's commit dates).
- Authors' own repositories can be ahead of the table: Mizuno's repository (rmizuno42/ddp) marks results with `exceeds_table` and dates each graph in `results.json`; his (11,2) 108 was not in the table when found (108 vertices, 594 edges, 11-regular, diameter exactly 2, `results/degree11-diameter2/certificate/graph.edges`).
- Comellas' table covers only degrees 3 to 16. For degrees 17 to 20, the sources are Loz-Pineda-Villavicencio (tables 1-9 matched every d = 17-20 value used, including N(20,9) >= 12,951,451,931 in Table 8, which equals Loz-Širáň's old (16,10) number but is not a Wiki transcription error), PolarStar (Lakhotia et al., arXiv:2302.07217, 2023: 1830, 2128, 2394 at diameter 3 for degrees 18 to 20), Isham-Lakhotia-Monroe-Petrini (arXiv:2608.27253: 2340, 2470, 2600) and Rajiv's papers.
- Some of Comellas' entries link an edge list that returns 404 but also a SageMathCell script (`sagecell.sagemath.org/?q=...`). The HTML that link returns holds the script's code URL-encoded inside `decodeURIComponent('...')`, so it can be read as text without running anything; the scripts define their graphs as sparse6 strings. The (10,4) 2632 script (`?q=qirfur`) defines `deg10D4w0` and `deg10D4` as the same string and `deg10D4w1` as a second 10-regular graph on 2632 vertices; they have 136 and 137 triangles, so they aren't isomorphic.
- combinatoricswiki.org serves a certificate for the wrong host (`*.grahameerskine.co.uk`), so its degree-diameter page can't be fetched; the newest Wayback snapshot is 2026-11-15.
- Zenodo's full-text search is close to useless for finding deposits: author surnames return unrelated work except for Yugeswardeenoo, whose name is rare. The reliable route is the table legend plus each author's own DOI series.
- Kerem Ozdemir's Zenodo record 23685374 (diameter-2 Cayley graphs for degrees 18 to 20 and more) improves only the Cayley table, not the general one.
- Defect-1 nonexistence for regular graphs (Bannai-Ito 1981) is stated only in a closing remark, without a full proof; Jørgensen 1992, Conde-Gimbert 2009 and Miller-Pineda-Villavicencio 2009 confirm the upper bounds credited to them. The (17,2) graph of order 274 in Loz-Pineda-Villavicencio is the EFH-Brown graph of Erdős-Fajtlowicz-Hoffman 1980.
- An improved Moore bound for girths seven and eleven (arXiv:2611.26037) is about girth, so it belongs to the cage family.

## Ideas

- A witness format for voltage lifts would reach records that `cayley-metacyclic` can't. Comellas' description pages present Yugeswardeenoo's entries as lifts over groups rather than Cayley graphs, and a lift of a base graph B over a group G has one orbit per vertex of B, so the diameter follows from |V(B)| searches instead of n, the same saving this format gets with |V(B)| = 1.
- For the small-k constants (k = 3 and 4 with d ≥ 10) and (5,6), (7,5), where the records are within reach of explicit graphs, better constructions matter. Options: other group families (semidirect products with non-cyclic kernels, as in Loz's and the Exoo tables), hill-climbing on the connection set instead of independent random tries, and known algebraic constructions for diameter 3, such as voltage graphs over Brown polarity graphs.
- Rajiv's and Bhakar's metacyclic graphs fit `cayley-metacyclic` directly; a lift format could be tried on the two records the format can't reach, (12,7) and (16,7).
- Adding false twins to other record graphs, as above.
