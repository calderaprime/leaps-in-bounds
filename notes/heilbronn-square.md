# Heilbronn triangle problem in a square

## Lower bounds: configurations

- The configurations in Stead's tables (`stead-heilbronn-square`) have points.txt files with exact decimal coordinates. The least area of those coordinates, computed exactly, matches the tables' value for every n from 3 to 36. For n = 11 and 16 the decimals approximate simple fractions (Goldberg's 1/27 grid and Beyleveld's 7/341 configuration), and using the fractions reaches the exact values.
- Optimal configurations have irrational coordinates, so a witness gives the least area of the decimal coordinates rounded down to ten significant digits.
- The checker computes all n choose 3 determinants in exact rational arithmetic: n = 36 takes well under a second, so n in the hundreds would be fine too.
- Tie-system polishing (solving the equations that make the smallest triangles equal, to high precision) is what the current records use to squeeze out the last digits.

## Upper bounds in Lean

- Hull argument (`Proofs/HeilbronnHull.lean`), for n = 10 to 36, below Kung's and Goldberg's 1/(n - 1): with h hull vertices, the triangulation gives 2n - h - 2 triangles (b <= 1/(2n - h - 2)), and the hull polygon has L1 perimeter at most 4, so an ear of area at most 8/h^2. The bound is max over h of min(1/(2n - h - 2), 8/h^2), e.g. 1/10 for n = 10 and 1/50 for n = 36, of order 1/(2n - 4 sqrt(n)). For n = 9 it gives only 1/8. Sharper ear bounds for convex h-gons in the square (the regular-polygon value is far smaller than 8/h^2) would improve every n.
- Cubic hull argument (`Proofs/HeilbronnCubic.lean`, reusing `Proofs/HeilbronnHull.lean`), for n = 9 to 35: uses the cubic ear bound 32/h^3 (Theorem 1.1 of S. Trela, *"The smallest vertex triangle in a fixed polygon"*, arXiv:2611.33233) in place of 8/h^2. With the same 2n - h - 2 triangulation count, this gives max over h of min(1/(2n - h - 2), 32/h^3). Trela's paper doesn't tabulate these finite bounds.
- Easy target not done: Kung's H(n) <= 1/(n - 1) for n >= 9 (via Goldberg 1972: some point is inside the square, since a side can't hold three points, and the lines from it through the other points cut the square into n - 1 pieces). For n <= 14, H(n) <= H(8) = (√13 - 1)/36 is stronger, given a proof for n = 8.
- Upper bounds for n = 5 to 8 need Lean proofs that haven't been found (see `certificates/blocked.yml`).

## Ideas

- Stead's tables are improved frequently (several records by AI-assisted searches), so check them for new records before searching. The values there for n = 61, 65 and 75 are below those for n + 1, which can't be optimal, since deleting a point never decreases the least area: deleting a point from the n + 1 configuration gives an improvement for those n, if the family is extended past 36.
- Asenath Tal's 2009 Technion MSc thesis (report MSC-2009-08) had the best known configurations for n = 17 to 22 until 2026, according to the Wolfram Demonstration Heilbronn Triangles in the Unit Square, but its PDF is no longer online.

## Ears that use the hull's area (square)

`Proofs/HeilbronnSquareAffine.lean` is the square version of the method in `notes/heilbronn-triangle.md`: four side directions, L1 length, b h^3 <= 32 (Trela) as the case θ = 0, and a gain when the hull has area above about 5/6, as it must at the critical h. It improves n = 10 to 36 but not n = 9.
