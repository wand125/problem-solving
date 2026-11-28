# The fairest cut of a disk by three lines

**Problem.** Three straight lines cut the unit disk into seven pieces (all three pairwise intersection points lie inside the disk). How large can the smallest piece be?

**Theorem.** The smallest of the seven pieces has area at most

  A* = 3√3 d² = 0.2002578391774967…  (that is, A*/π = 0.0637440499960008320835…),

where d = 0.196315152545136384636030160643… is the unique root in (0, 1/2) of

  6√3 d² = 3(arccos d − d√(1−d²)) − π.

Equality holds only for the symmetric configuration: three lines with normals 120° apart, each at distance d from the center (unique up to rotation and reflection). In that configuration the central triangle and the three corner pieces all have area A*, and the three edge pieces are larger (area 0.7802… each).

Brown and Godbole [1] read this value, about 0.2, from a graph within a one-parameter family of symmetric configurations. The theorem shows that the symmetric configuration is optimal among *all* configurations.

## Prior work

Buck and Buck [2] showed that no convex region can be cut by three lines into seven pieces of equal area, and that three concurrent lines can always cut it into six pieces of equal area. A continuity proof of the six-piece statement is given by Courant and Robbins [3]. Scott extended the result to higher dimensions in 1990; see the survey of mass partitions by Roldán-Pensado and Soberón [4].

Steiger, Szegedy and Zhao [5] studied cuts by three lines whose six outer pieces have equal area, with a central triangle of area z. For each direction there is exactly one such cut. By a theorem of Sholander, quoted there, z is at most 1/49 of the total area, with equality for triangles, and z = 0 for every centrally symmetric body. In their introduction they conjecture that the triangle is the extreme convex body for the problem of making the smallest piece as close as possible to the largest.

Brown and Godbole [1] assumed that the central triangle is equilateral and centred at the centre of the disk, which leaves a one-parameter family. Within this family they examined the variance, the mean absolute deviation and the smallest piece, and read the largest possible smallest piece, about 0.2 for radius 1, from a graph. They did not prove that this family is optimal. Their open problem (ii) in §4 asks whether the minimum-variance cut is still optimal when non-symmetric cuts are allowed. That question concerns the variance, not the smallest piece; the variance version remains open.

In the sources we searched, we found no proof of the maximum of the smallest piece over arbitrary configurations. The search covered arXiv, MathOverflow, Mathematics Stack Exchange, the survey [4] and work citing Buck and Buck.

## Proof

Areas below are ordinary areas (not divided by π).

**Notation.** Let Δ be the triangle formed by the three lines. Its vertices v_1, v_2, v_3 lie in the open unit disk. Let α_i be the interior angles and t_i = α_i/2, so that Σ t_i = π/2. Let p be the semiperimeter.

The pieces are of three kinds:
- the central triangle T = |Δ|;
- the corner pieces C_i: the vertical-angle cone at v_i (opposite to Δ) intersected with the disk;
- the three edge pieces.

Let b_i be the unit vector along the bisector of the corner cone at v_i, pointing away from Δ, and put x_i = v_i · b_i, with the center of the disk as origin.

Let W(x, t) be the area of the intersection of the unit disk with the wedge of half-angle t whose apex is (x, 0) and whose axis points in the +x direction.

**Step 1.** The smallest piece is at most min(T, C_1, C_2, C_3), so it suffices to bound this minimum.

**Step 2 (an identity).** p = Σ x_i cos t_i.
Let e_ij = (v_i − v_j)/|v_i − v_j|. Then 2 cos t_i · b_i = e_ij + e_ik. Take the inner product with v_i and sum over the vertices. Edge ij contributes v_i·e_ij + v_j·e_ji = |v_i − v_j|, so the sum is the perimeter 2p.

**Step 3 (moving a corner onto the axis).** C_i ≤ W(x_i, t_i).
Use coordinates in which b_i is horizontal, and write v_i = (x_i, y_i). For each abscissa X ≥ x_i, the vertical section of the cone is an interval of length 2(X − x_i) tan t_i centred at y_i, and the section of the disk is an interval centred at 0. Two intervals of fixed lengths overlap the most when their centres coincide, that is, when y_i = 0. Integrate over X.

**Step 4 (the wedge area).** Put H = √(1 − x² sin² t), L = H − x cos t and β = t − arcsin(x sin t). Then
- W(x, t) = β − x sin β;
- W_x = −2L sin t and W_t = L²;
- W(1, t) = 0 and W(−1, t) = 2t + sin 2t.

Here H > 0 and L > 0, so W is strictly decreasing in x.

**Step 5 (a concavity lemma).** Fix a > 0. On the interval of t where a < 2t + sin 2t, define ξ_a(t) by W(ξ_a(t), t) = a. Then f_a(t) = ξ_a(t) cos t is strictly concave. Indeed, ξ_a' = L/(2 sin t), and a direct computation gives

  f_a'' = −(15/16) H − (2L − H)²/(16 H) − (3/4) L cot² t < 0.

**Step 6 (comparison at fixed perimeter).** Let a = min_i C_i > 0. By Step 3 and Step 4, x_i ≤ ξ_a(t_i). The admissible t-set is an interval containing every t_i, because a ≤ C_i ≤ W(x_i, t_i) < W(−1, t_i). By Step 2, cos t_i > 0 and Jensen's inequality,

  p ≤ Σ f_a(t_i) ≤ 3 f_a(π/6) = (3√3/2) ξ_a(π/6).

Put u = 2p/(3√3), the circumradius of the equilateral triangle with semiperimeter p. Then u ≤ ξ_a(π/6), and since G(u) := W(u, π/6) is decreasing,

  min_i C_i ≤ G(u).

On the other hand, Heron's formula and the AM–GM inequality give T ≤ p²/(3√3) = (3√3/4) u².

The two right-hand sides are exactly the corner area and the triangle area of the centred equilateral triangle with circumradius u.

**Step 7 (one variable).** Hence min(T, C_i) ≤ min{(3√3/4) u², G(u)}. The first function is increasing in u and the second is decreasing, so the maximum is attained at their crossing u = 2d, where the value is 3√3 d² = A*.

**Step 8 (equality and the seven pieces).**
- *Equality forces the symmetric configuration.* Equality requires u = 2d and an equilateral triangle. Writing v_i = z + 2d b_i, the corner constraints give x_i ≤ 2d, while Step 2 forces their average to equal 2d. Hence z · b_i = 0 for every i, so z = 0.
- *The bound is attained by seven pieces.* In the symmetric configuration each edge piece strictly contains the reflection through the centre of the opposite corner piece. Therefore all seven pieces have area at least A*. ∎

## Checking

- `check_sym.py` (SymPy) verifies the identities of Step 4 and the formula for f_a'' in Step 5 symbolically (the differences simplify to 0).
- `check_num.py` (mpmath, 30 digits) checks the following numerically:
  - the wedge formula and its derivatives;
  - the sign of f_a'' on a grid;
  - the crossing u = 2d;
  - the value of A*.
- `lean/` contains a Lean 4 formalization (Lean v4.33.1, Mathlib v4.33.1) of the whole theorem.
  - It covers the upper bound, its attainment by the symmetric configuration, the uniqueness of that configuration up to rotation, and the bounds 0.19631515 < d < 0.19631516 and 0.0637440 < A*/π < 0.0637441.
  - Every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
  - See `lean/README.md` for the statements and how to build.

## References

[1] F. E. Brown and A. P. Godbole, *The fair and random maximal division of "pizza"*, arXiv:math/0512177 (2005).

[2] R. C. Buck and E. F. Buck, *Equipartition of convex sets*, Math. Mag. 22 (1949).

[3] R. Courant and H. Robbins, *What Is Mathematics?*, Oxford University Press, 1941.

[4] E. Roldán-Pensado and P. Soberón, *A survey of mass partitions*, arXiv:2010.00478.

[5] W. Steiger, M. Szegedy and J. Zhao, *Six-way equipartitioning by three lines in the plane*, Proc. Canadian Conference on Computational Geometry (CCCG 2010).

## Credit

Hiroaki Hosono (wand125), with AI assistance (OpenAI Codex, Anthropic Claude).
