# Heilbronn triangle problem in a triangle

## Upper bounds by hull ears (Lean)

Proved in Lean (`Proofs/HeilbronnHull.lean`) for n = 9 to 36, as for the square (see `notes/heilbronn-square.md`), but the ear bound uses the hexagonal norm N(u) = (|x| + |y| + |x + y|)/2, whose unit ball is the difference body of the triangle: a convex polygon in the triangle has N-perimeter at most 3 and |det(u, v)| <= N(u) N(v), so some ear has at most 9/h^2 of the triangle's area. The bounds are max over h of min(1/(2n - h - 2), 9/h^2): 1/8 for n = 9, 1/49 for n = 36.

Cubic hull argument (`Proofs/HeilbronnTriangleCubic.lean`, reusing `Proofs/HeilbronnHull.lean` and `Proofs/HeilbronnCubic.lean`), for n = 9 to 36: replaces the 9/h^2 ear bound with the cubic bound 54/h^3 of the triangle's area (bounding the sum of hexagonal-normalized direction determinants by 6 via a piecewise-linear potential along the unit hexagon, then applying 3-variable AM-GM). Combined with the 2n - h - 2 triangulation count, this gives max over h of min(1/(2n - h - 2), 54/h^3), improving all 28 bounds from n = 9 (1/9) to n = 36 (1/56).

## Lower bounds from Stead's tables

Configurations for n = 3 to 36 come from Stead's tables (`stead-heilbronn-triangle`), in the triangle (0, 0), (1, 0), (0, 1), with areas doubled to make them fractions of the triangle's area. For n = 4, 7 and 9 the 30-digit decimals there approximate simple fractions (the n = 9 configuration is on a 1/56 grid), and the certificates use the fractions, which reach 1/3, 7/72 and 43/784 exactly. See `notes/heilbronn-square.md` for the checker and rounding.

## Ideas

n = 8 has the upper bound 35555/2^19 < 0.067816 (Chen, Zeng and Zhou 2013, by a subdivision search like De Comité and Delahaye's). It is conjectured to be twice the real root of a septic (Chen, Zeng and Zhou), supported numerically by Sudermann-Merx (arXiv:2607.15021) and by Ethan Hendren's AI-assisted branch and bound (November 2026). An independent check of Hendren's proof could support an attested upper bound.

## Ears that use the hull's area

`Proofs/HeilbronnTriangleAffine.lean` measures edges with the gauge of the triangle of the three side directions instead of the hexagonal norm: perimeter at most 3, and the triangle swept by the unit directions has half the hexagon's area, which gives b h^3 <= 27, the affine-perimeter inequality for a triangle (L. Fejes Tóth), sharp for polygons (D. Trela, arXiv:2611.33233). Only hulls of area about 3/4 of the triangle (midpoint parabolas) come close to it, while the triangulation needs an area of at least (2n - h - 2) b, close to 1 at the critical h. So each tangent direction is also weighted by (1 + θ t(1-t))^-2, with t the slope within its cone, which trades perimeter against the area cut off at the corners (a one-dimensional variance inequality in each cone). The argument uses finitely many chords of the corner parabolas and no integrals except for the weight.

Ideas, not proved: the best weight solves W'' = -c/(1 + W)^3 and, numerically, would gain about 1% more. For h not divisible by 3 the sharp ear constant is probably smaller than 27/h^3.
