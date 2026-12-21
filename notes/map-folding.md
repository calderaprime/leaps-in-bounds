# Map folding

## Exact counts by listing every folding (generators)

Lower bounds are certified by listing every folding. Sizes reached, with counts matching OEIS A001415, A001416 ([OEIS A001416](https://oeis.org/A001416)) and A001418 where those exist:

- Plain witnesses: 2 × 2 to 2 × 8, 3 × 3 and 4 × 4. The largest (2 × 8, 320,896 foldings) is 330 kB with xz. 3 × 4 (15,552) and 3 × 5 (201,240, 224 kB with xz) likewise.
- Generators (`format: generator`, output `stacks`): 2 × 9, 2 × 10, 3 × 6, 4 × 5, 3 × 7, 2 × 11 and 4 × 6. The search inserts the cells into the stack one at a time in row-major order. Inserting cell k adds creases to its left and upper neighbours; a gap is allowed for one of them when it's in the same region of the nested creases already on that edge as the neighbour, found by one scan of the stack per edge. Crossings among placed creases can't be undone by later insertions, so this finds every folding once.
- Generators with cyclic turns: 5 × 5, 3 × 8 and 2 × 12. A stack is a folding when no two creases on the same edge cross. With the levels of the stack around a circle the creases are chords, and turning the circle doesn't change which chords cross, so moving the bottom cell of a folding to the top gives a folding, and every folding is a turn of exactly one that has cell 0 at the bottom. The search is the one above with no cell inserted below cell 0, which makes it `mn` times smaller, and each stack found is printed with its `mn` turns (slices of the stack written twice). For 3 × 6, 2 × 9 and 4 × 5 the output is the same set of stacks as the plain generator's, 14 to 17 times faster.

Generating and checking, on a busy machine:

| Map | Foldings | Output | Time | Memory |
| --- | --- | --- | --- | --- |
| 2 × 9 | 1,787,904 | 34 MB | about 2 min | |
| 3 × 6 | 2,016,432 | 38 MB | about 2 min | |
| 4 × 5 | 6,139,920 | 129 MB | about 10 min | 1.8 GB |
| 2 × 10 | 9,381,840 | 197 MB (just under the 200 MB limit) | about 19 min (8 min of CPU) | 2.6 GB |
| 3 × 7 | 21,582,624 | | about 7 min, with another check alongside | |
| 2 × 11 | 51,081,844 | | about 25 min, with another check alongside | |
| 4 × 6 | 94,808,928 | | 16 min alone | 2.9 GB |
| 5 × 5 | 186,086,600 | 4.8 GB, with turns | 163 s alone | |
| 3 × 8 | 201,060,768 | 5.0 GB, with turns | 163 s alone | |
| 2 × 12 | 266,680,992 | 6.7 GB, with turns | 247 s alone | 6.8 GB |

For the plain generators the generator is the limit once the checker reads generator output as a stream: the Python search finds about 100,000 foldings a second on one core. 4 × 6 failed verification when run alongside another check, because its generator didn't finish within the checker's hour, so verify it alone. With turns, generating and checking run at about a million foldings a second on 8 cores, and memory is the limit: counting the distinct stacks keeps 8 bytes for each and about three times that while merging. The next sizes, 2 × 13 (1,429,703,548), 4 × 7 (1,483,144,208) and 3 × 9 (1,944,012,744), would take about half an hour at that rate but over 30 GB (estimated, not run).

## Lean upper bounds by relative-rank insertion

An exact count for the trusted map folding predicate via canonical cyclic cuts, insertion by relative rank, and disjoint groups of frontier states. Each cell is inserted at a gap of the existing stack. Interval tests compare the gap and the older endpoint with the interval of the older crease. The larger cases use a natural-number bit set for the allowed gaps. All equivalences, including transposition and the finite partition, have Lean proofs.

- The proof counts row-major height lists after a canonical cyclic cut. It packs heights as base-16 digits with a proved correspondence to the list search and checks each subcount in the kernel. It reaches the exact counts for 2 × 2 to 2 × 8, 3 × 3 and 4 × 4. A separate C++ run compared the full output of exhaustive permutation and insertion searches for five small sizes, and the independent C++ enumerator and generated Lean tables agree with the counts reported by Lunnon (1971).
- 3 × 4 and 3 × 5 (`MapFoldingParallel.ThreeByFour` and `MapFoldingParallel.ThreeByFive`): the proofs transpose to 4 × 3 and 5 × 3 and reuse the existing packed, cyclically normalized enumeration. Each schedule is checked against the crease rules. An equality checks the complete ordered frontier against the concatenated blocks, and the kernel checks each block subtotal. The frontier splits have depths 9 and 10, with 12 and 56 blocks respectively.
- For 3 × 5, direct column-first insertion and transposed row-first insertion have the same frontier sizes and the same multisets of rules at each step. The transpose uses the existing correctness theorem and avoids a separate column-first relabeling proof. An independent C++ search inserted into every linear stack gap, checking crossings of explicit crease pairs, and reproduced both counts.
- Replay times grow with the count: about 4.5 minutes for 2 × 8 and 5 minutes for 4 × 4, split into blocks of frontier states that Lake builds in parallel.

## Lean upper bounds by sub-rectangle block decomposition

For any $r \times s$ sub-rectangle embedded inside an $m \times n$ map at offset $(r_0, c_0)$, restricting a folding $\ell : \mathrm{Fin}\ m \times \mathrm{Fin}\ n \simeq \mathrm{Fin}(mn)$ to the sub-rectangle and replacing its occupied levels by their relative ranks in $\mathrm{Fin}(rs)$ yields a valid folding of the $r \times s$ map: shifting row or column indices by a constant preserves crease parity, and any strictly monotone order isomorphism preserves the `Cross` predicate.

Splitting an $(m_1 + m_2) \times n$ map horizontally into an $m_1 \times n$ block and an $m_2 \times n$ block induces an injection from valid foldings into triples consisting of (1) the subset of $m_1 n$ levels occupied by the first block (which determines the complementary level set of the second block), (2) the restricted folding of the first block, and (3) the restricted folding of the second block. This yields the binary counting inequalities
$$F(m_1 + m_2, n) \le \binom{(m_1 + m_2)n}{m_1 n} F(m_1, n) F(m_2, n),$$
$$F(m, n_1 + n_2) \le \binom{m(n_1 + n_2)}{m n_1} F(m, n_1) F(m, n_2),$$
where the vertical split follows immediately from the horizontal split and `MapFoldingTranspose.count_transpose`. Applying these inequalities recursively along any guillotine partition of $m \times n$ into blocks $\{r_i \times s_i\}$ gives the multinomial upper bound
$$F(m, n) \le \frac{(mn)!}{\prod_i (r_i s_i)!} \prod_i U(r_i, s_i)$$
from any certified upper bounds $U(r_i, s_i) \ge F(r_i, s_i)$.

In Lean 4, `LeapsInBounds.Proofs.MapFoldingBlocks` proves the restriction theorem and binary-split combinators, and `LeapsInBounds.Proofs.MapFoldingBlocksBounds` applies them recursively using previously certified small map and stamp upper bounds (`1×1` through `1×8`, `2×2` through `2×8`, `3×4`, `3×5`, and `4×4`).

Lunnon's "Multi-dimensional map-folding" (*The Computer Journal* 14(1), 1971) gives no finite upper bounds of this kind for these sizes.

## Two noncrossing matchings along the rows

In each row join successive columns, separating the arcs by the parity of the smaller column index (numbered from zero). For each parity record one bit per level, marking the lower endpoints. Record the first-column levels in row order and the last-column levels as an unordered set. These tell us which levels are unmatched on each side. Skip those levels, push each marked level and pop at each unmarked level. Matching to an earlier opening while a later one is still on the stack would force a crossing.

From each first-column level, follow the reconstructed pairs with alternating parity to read off a whole row. Thus for $N = mn$ and $n > 0$ we get
$$F(m,n) \le \frac{N!}{(N-m)!} \binom{N}{m} 4^N.$$
The proof in `MapFoldingArcs.lean` uses induction on the closing level for uniqueness. The estimate ignores the creases between rows and counts even bit strings with impossible numbers of openings. Restricting each string to the correct weight could tighten it further.

### Dyck words and the first column

For width $n\ge 2$, the first and last columns occupy disjoint sets of $m$ levels. The relative order of the first column is a folding of a strip of $m$ stamps since ranking its levels preserves crossings. The last column only needs its set. These data determine the unmatched levels for both parities. After skipping them, a closing in any prefix has a distinct earlier opening in that prefix. Thus each matching gives a Dyck word, and the same reconstruction by alternating partners works.

With $a=m\lfloor n/2\rfloor$, $b=m\lfloor(n-1)/2\rfloor$, Catalan numbers $C_i$ and any stamp upper bound $S_m$, this gives
$$F(m,n)\le \binom{mn}{m} S_m \binom{mn-m}{m} C_a C_b.$$
The empty matching at width two contributes $C_0=1$. The two words can still describe paths of the wrong lengths or leave disconnected cycles. See `MapFoldingCatalan.lean`.

## Trivial upper bound

(mn)! in Lean (`MapFoldingFactorial.lean`, using `StampFoldingSmall.count_le`). The factorial is checked by `rfl` with `maxRecDepth` raised, about a second for 126!.

## Product lower bounds

For foldings `s` of the strip of `n` and `t` of the strip of `m` (levels `s(j)`, `t(i)`), the cell `(i, j)` at level `t(i) n + s(j)` for even `i` and `t(i) n + n - 1 - s(j)` for odd `i` is a folding: fold every row the same way, then fold the strip of rows. The same with rows and columns swapped gives as many more, and the two sets don't overlap for `m, n >= 2` (a row and a column can't both be contiguous in the stack). So there are at least `2 s(m) s(n)` foldings, but this isn't proved in Lean: the witnesses list products rather than a proved count.

- Plain witnesses list the first products in lexicographic order, as many as fit in about 430 kB with xz (80000 to 120000). The checker accepts cells as comma-separated decimals for maps of more than 36 cells.
- Generators print many more. The generator lists the foldings of the shorter strip, loops over those of the longer strip as a depth-first search finds them, and writes each row once per strip folding, so that each product is a join of the rows in the order of the other strip folding; it takes seconds. With the streaming checker, maps of more than 36 cells are written with two base-36 characters per cell, and the number printed is set by checking time, about 5 minutes each: all 2 s(m) s(n) products where that fits (3 × 15: 62,432,280; 4 × 9, 4 × 11 to 4 × 14; 5 × 9 to 5 × 13; 6 × 8 to 6 × 12; 7 × 8 to 7 × 11), and otherwise as many as fit, half of each kind, from 133 million for 3 × 16 down to 51 million for 7 × 18. Checking runs at about 170,000 stacks a second for 7 × 18 (126 cells) on an 8-core laptop, faster for smaller maps. Verified two at a time, they took 9 s to 15 minutes each (most 4 to 10 minutes). The earlier generators of this kind were limited to 200 MB of output (500,000 to 1,590,000 products).

## Pitfalls

- A table on Code Golf Stack Exchange (question 276709) has 4 × 5 to 4 × 8, 4 × 10, 5 × 6 to 5 × 8 and 6 × 7, but its 4 × 9 entry conflicts with its 9 × 4 entry.

## Ideas

- Past 2 × 12 the exact counts need a count of distinct stacks that takes less memory, not a faster generator. If a witness listed only the foldings with cell 0 at the bottom and the checker multiplied their number by `mn` (sound by the argument for cyclic turns above), 2 × 13, 4 × 7 and 3 × 9 would be 53 to 72 million stacks each.
- Reversing the stack and the symmetries of the map (flips, and the transpose of a square map) also take foldings to foldings, but some foldings are fixed by a combination of them and turns (the 5 × 5 count isn't divisible by 400), so using them needs a canonical form. Not tried, as the generator isn't the limit any more. Before the turns, keeping the partial stack as bytes of cell numbers instead of a string of digits gave the same output only 16% faster.
- A Lean proof of `count m n >= 2 * count 1 m * count 1 n` (the product construction above) would give much better lower bounds from the stamp counts, once those are proved in Lean.
- More Lean upper bounds from the counting procedure above, such as 2 × 9.
