# Covering designs

## Coverings from the La Jolla Covering Repository

The repository's coverings (la-jolla-covering-repository: covers.json in Zenodo record 24119701, 4.2 GB) give every upper bound in range. The file lists each covering as `"C(v,k,t)": [` followed by one block per line, so it can be read line by line rather than parsed whole; the coverings with v <= 16 and k <= 8 come in its first half, except those with t = 7. Points are numbered from 1, as in the `blocks` witness format. Every covering in range passed the checker with exactly the size in coverdata.json.

## Lean: the Schönheim bound

`formal/LeapsInBounds/Proofs/CoveringDesignSchonheim.lean` proves C(v,k,t) >= schonheim v k t for every v, k and t, with schonheim the iterated bound ceil(v/k ceil((v-1)/(k-1) ...)). The induction is on t, over a ground set `S : Finset α` in any type rather than `Fin v`, so that the blocks through a point x, with x erased, are again a covering design of `S.erase x` with no change of type. Each constant then needs only `lowerBound_of_le_schonheim (by decide)`, which evaluates the bound in the kernel; all of them build in about two seconds.

## Matching two point links

In a hypothetical 23-block (14,8,4) covering, two points of degree 13 must occur together in six blocks (dwares-2026-c1484, Section 2). Delete both points. The six common rows and each side’s seven private rows must cover all triples on the remaining twelve points. For each common family, take orbit representatives on one side and all labelled choices on the other. A permutation used to normalize the first side must also act on the second. Reducing the two sides independently can discard distinct alignments.

For the quadruples still uncovered, let s(i,j) count the distinct third points appearing with i and j in such a quadruple. Each additional block through that pair supplies at most six third points. For each i, sum ceil(s(i,j)/6) over j distinct from i, divide by seven and round up to bound the number of further blocks through i. The sum over i is at least 27 in every alignment. The three remaining blocks supply only 24 point incidences.

## Pitfalls

- The repository's log enters its starting values as 'JCD article' (Gordon, Kuperberg and Patashnik 1995), dated 1996. Those are the paper's tables, which credit earlier constructions in turn.
- Gordon's errata page (dmgordon.org/errata) withdraws the paper's C(14,7,3) <= 14, which came from a bug in a program, and the optimality stars on its (11,7,6) covering of 84 blocks and (14,5,3) covering of 47. Radziszowski later showed C(14,7,3) = 15.
- Sidorenko's Turán survey (1995) uses T(n,k,r) = C(n,n-r,n-k), and some of its small claims are off (T(9,7,4) = 4 where C(9,5,2) = 5; T(12,8,4) <= 26 probably means T(12,7,4)). Mills (1979) and Todorov (1985) settle every C(n,k,t) <= 3(t+2)/2 by explicit conditions on n/k; checking those conditions by script against the repository found no disagreement.
- Applegate, Rains and Sloane's C(13,7,6) >= 257 isn't in the repository, which gives 251.
- The repository's lower bounds come with no sources, and some changed between the snapshot on GitHub (2022-12) and the Zenodo release of the frozen database (2026-11), which is the one to use.

## Pair coverings with v = r(k − 1) + 1

For 2 ≤ r < k, call a point tight if its degree is r. Each pair through it occurs exactly once. If there are more than k tight points, choose a tight point outside a given block A. Its r incident blocks cover A, so at least one meets A twice. A block meeting A in a tight point can meet it only there. Thus A has at most r − 1 tight points. Counting from any tight point gives at most 1 + r(r − 2) tight points altogether in this case.

[CoveringDesignTight.lean](../formal/LeapsInBounds/Proofs/CoveringDesignTight.lean) uses the larger of these two caps to bound the sum of degrees from below. The resulting pair bounds can be lifted with `CoveringDesignLift.pointDeletion`. When r(k − 1) exceeds v − 1, the uniqueness step no longer follows from the degree alone.

## Counting repeated pairs and triples

- [CoveringDesignMoments.lean](../formal/LeapsInBounds/Proofs/CoveringDesignMoments.lean) divides a fixed weight for each ordered pair of distinct blocks among their common points. At a point x, the sum of the intersection sizes less one over these pairs equals the sum of q(q − 1) over other points y, where q counts blocks containing x and y. Bounding this sum gives a lower bound on the weight received by x.
- [CoveringDesignLinks.lean](../formal/LeapsInBounds/Proofs/CoveringDesignLinks.lean) bounds how often a pair can occur in a triple covering. Count partners of each remaining point in the blocks through the first point, separating the blocks through both. The resulting cap on pair multiplicities can contradict the degree required at a point above the minimum.
- [CoveringDesignCentre.lean](../formal/LeapsInBounds/Proofs/CoveringDesignCentre.lean) chooses a block A through a point x of small degree. For every y outside A, triples through y must cover all pairs inside A minus x. [CoveringDesignSmall.lean](../formal/LeapsInBounds/Proofs/CoveringDesignSmall.lean) bounds the cost of completing the pairs left over by the other blocks through x, dividing each remaining block's weight among its points outside A.
- [CoveringDesignStars.lean](../formal/LeapsInBounds/Proofs/CoveringDesignStars.lean) and [CoveringDesignBalance.lean](../formal/LeapsInBounds/Proofs/CoveringDesignBalance.lean) treat the six blocks through a minimum-degree point as rows. When the other points give intersecting triples of rows, at most ten different triples occur. Row sums bound the multiplicity of each triple, while a parity argument forces many of the triples to occur only once.

For (10,5,3), (12,6,3) and (14,7,3), counting incidences at the candidate sizes 16, 14 and 14 forces every point to have the same degree. To test the limits of the local argument, represent each other point by the set of incident rows in a single point link. Fill columns in decreasing size, requiring pairwise intersection, column size at least three, distinct rows and row sum k − 1. Feasible single links survive in all three cases. A further test is to match the multiplicity of each triple across its three links.

## Ideas not yet tried

- coveringrepository.com lists C(15,7,5) <= 186 against the repository's 189, with no covering available to automated access; a covering of that size would be a certificate.

- Lower bounds above the Schönheim bound in Lean: an exhaustive search up to symmetry whose result is checked in Lean.
- Upper bounds below the repository's records: local search on blocks (simulated annealing or tabu, as the repository's contributors used), and coverings invariant under a cyclic or affine group, which the repository's 'hill-climb on cyclic orbits' and 'affine orbits' entries used.
