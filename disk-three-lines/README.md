# The fairest cut of a disk by three lines: the smallest piece and the variance

*Version 2, 28 November 2026.*

**Problem.** Three straight lines cut the unit disk into seven pieces (all three pairwise intersection points lie inside the disk). How large can the smallest piece be?

**Theorem 1.** The smallest of the seven pieces has area at most

  A* = 3√3 d² = 0.2002578391774967…  (that is, A*/π = 0.0637440499960008320835…),

where d = 0.196315152545136384636030160643… is the unique root in (0, 1/2) of

  6√3 d² = 3(arccos d − d√(1−d²)) − π.

Equality holds only for the symmetric configuration: three lines with normals 120° apart, each at distance d from the center (unique up to rotation and reflection). In that configuration the central triangle and the three corner pieces all have area A*, and the three edge pieces are larger (area 0.7802… each).

Brown and Godbole [1] read this value, about 0.2, from a graph within a one-parameter family of symmetric configurations. Theorem 1 shows that the symmetric configuration is optimal among *all* configurations.

**Theorem 2 (the variance).** Every cut of the unit disk by three lines into seven pieces satisfies ΣA_i² > π²/6. The bound is sharp, and a sequence of seven-piece cuts with ΣA_i² → π²/6 must converge to three diameters at 60°, which cut the disk into six equal sectors. Since the areas sum to π, no seven-piece cut has smaller variance than these six sectors. This answers question (ii) of Brown and Godbole [1] in the affirmative.

## Prior work

Buck and Buck [2] showed that no convex region can be cut by three lines into seven pieces of equal area, and that three concurrent lines can always cut it into six pieces of equal area. A continuity proof of the six-piece statement is given by Courant and Robbins [3]. Scott extended the result to higher dimensions in 1990; see the survey of mass partitions by Roldán-Pensado and Soberón [4].

Steiger, Szegedy and Zhao [5] studied cuts by three lines whose six outer pieces have equal area, with a central triangle of area z. For each direction there is exactly one such cut. By a theorem of Sholander, quoted there, z is at most 1/49 of the total area, with equality for triangles, and z = 0 for every centrally symmetric body. In their introduction they conjecture that the triangle is the extreme convex body for the problem of making the smallest piece as close as possible to the largest.

Brown and Godbole [1] assumed that the central triangle is equilateral and centred at the centre of the disk, which leaves a one-parameter family. Within this family they examined the variance, the mean absolute deviation and the smallest piece, and read the largest possible smallest piece, about 0.2 for radius 1, from a graph. They did not prove that this family is optimal. Their open problem (ii) in §4 asks whether the minimum-variance cut is still optimal when non-symmetric cuts are allowed. That question concerns the variance, not the smallest piece. Theorem 2 answers it in the affirmative; the proof is in the section on the variance below.

The result of Steiger, Szegedy and Zhao explains why the variance bound is not attained by seven pieces. Six equal outer pieces with a central triangle of area z > 0 would give ΣA_i² = π²((1 − z/π)²/6 + (z/π)²), which is below π²/6 for small z. Such cuts do not exist for the disk, which is centrally symmetric. They do exist for a triangle: Steiger, Szegedy and Zhao give a cut of a triangle into six outer pieces of 8/49 and a central piece of 1/49 of the total, with normalized sum of squares 55/343 < 1/6. So the variance theorem depends on the shape of the disk.

In the sources we searched, we found no proof of the maximum of the smallest piece over arbitrary configurations. The search covered arXiv, MathOverflow, Mathematics Stack Exchange, GitHub (repository and code search), the survey [4] and work citing Buck and Buck. In the same sources we found no proof of the variance statement of Theorem 2.

## Proof of Theorem 1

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
Use coordinates in which b_i is horizontal, and write v_i = (x_i, y_i). For each abscissa X ≥ x_i, the vertical section of the cone is an interval of length 2(X − x_i) tan t_i centred at y_i, and the section of the disk is an interval centred at 0. Two intervals of fixed lengths overlap the most when their centres coincide, that is, when y_i = 0. Integrate over X (Fubini's theorem).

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

## Proof of Theorem 2 (the variance)

**Sign moments.** Write the triangle as {n_i·x ≤ h_i} with outer unit normals n_i, and let σ_i = +1 on the triangle side of line i and −1 on the other side. Put m_S = ∫_D Π_{k∈S} σ_k for S ⊆ {1,2,3}, M = m_1 + m_2 + m_3 and T = |Δ|. Two points lie in the same piece exactly when Π_k (1 + σ_k(x)σ_k(y))/2 = 1. Integrating over D × D gives

  ΣA_i² = (π² + F)/8, F = Σ m_k² + Σ m_kl² + m_123²,

so Theorem 2 is the inequality F > π²/3. Counting signs on each piece gives Σ m_kl = 4T − π and m_123 = 4T − M. With Σ m_kl² ≥ (Σ m_kl)²/3 and min_x {(x − M)² + x²/3} = M²/4, every seven-piece cut satisfies

  F − π²/3 ≥ Q − (8π/3)T, Q = Σ m_i² + M²/4.

A slice of the disk gives m_i = f(h_i) with f(t) = 4∫_0^t √(1 − s²) ds.

**Restricting a counterexample.** Suppose F ≤ π²/3 and put B = 73/5. Then m_i² ≤ π²/3 < f(1/2)², so |h_i| < 1/2. Since f(t)/t decreases in |t|, √B ≤ m_i/h_i ≤ 4. At a vertex where sides i and j meet at angle x, take coordinates (X, Y) of the vertex along and across the bisector. Then

  m_ij = 2x − π + 2 sin x (X² − Y²), h_i² + h_j² = (1 − cos x)X² + (1 + cos x)Y².

For x ≤ 32° these, with m_ij² ≥ −(5/2)m_ij − 25/16 and X² ≤ 1, give m_i² + m_j² + m_ij² ≥ H(x), where H(x) = B(1 − cos x) + (5/2)d(x) − 25/16 is decreasing and d(x) = π − 2x − 2 sin x. Order the angles α ≤ β ≤ γ. Since H(26°) > π²/3, we have α > 26°. If γ ≥ 116°, then α ≤ 32° and β < 38°. The pair moment at the β-vertex is then at most −d(38°) < 0, and H(32°) + d(38°)² > π²/3. So every angle lies in (26°, 116°).

**Cauchy–Schwarz.** Let a_i = sin α_i, where α_i is the angle opposite side i. The sine rule and the area formula give T = (Σ a_i h_i)²/(2a_1a_2a_3). Put c = (Σ a_i)/7 and w_i = √B a_i h_i/m_i (with w_i = √B a_i/4 when h_i = 0). Then c ≤ w_i ≤ a_i, and Cauchy–Schwarz applied to √B Σ a_i h_i = Σ (w_i − c)m_i + 2c·M/2 gives BT ≤ QK, where K = (1/7)Σ g(α_i) and g(x) = (6 cos x − 1)/sin x. On the region where every angle lies in [26°, 116°], Σ g is Schur-convex by the Schur–Ostrowski criterion, because g'(x) ≤ g'(y) for x ≤ y reduces to 1 + cos x cos y ≤ 6(cos x + cos y). The point (26°, 38°, 116°) majorizes the region, so K ≤ 1.71958… < 1.72. Since (8π/3)·1.72 < B and T > 0, we get (8π/3)T < Q, hence F > π²/3, a contradiction.

**Sharpness.** If the lines cut the disk into k ≤ 6 pieces, Cauchy–Schwarz gives ΣA_i² ≥ π²/k ≥ π²/6, with equality only for six equal pieces, that is, three diameters at 60°. Moving one diameter slightly gives seven-piece cuts with ΣA_i² arbitrarily close to π²/6. Conversely, take seven-piece cuts with ΣA_i² → π²/6. Each line meeting the disk is given by a direction and a distance in [0, 1], so the lines range over a compact set, and by the Bolzano–Weierstrass theorem we may pass to a convergent subsequence. If the limit has a central triangle of positive area, the argument above applies to it (only X² ≤ 1 was used about the vertices) and gives ΣA_i² > π²/6, which is impossible. Otherwise the limit has at most six pieces and must be the three diameters at 60°. ∎

## Checking

- `check_sym.py` (SymPy) verifies the identities of Step 4 and the formula for f_a'' in Step 5 symbolically (the differences simplify to 0).
- `check_num.py` (mpmath, 30 digits) checks the following numerically:
  - the wedge formula and its derivatives;
  - the sign of f_a'' on a grid;
  - the crossing u = 2d;
  - the value of A*.
- `check_variance_constants.py` (python-flint arb, 200 bits) verifies by interval arithmetic the 14 numerical inequalities used in the proof of Theorem 2, among them H(26°) > π²/3, H(32°) + d(38°)² > π²/3, K(26°, 38°, 116°) < 1.72 and (8π/3)·1.72 < B.
- `lean/` contains a Lean 4 formalization (Lean v4.33.1, Mathlib v4.33.1) of both theorems.
  - For Theorem 1 it covers both sides: the upper bound (the smallest piece is at most A* for every cut) and the matching lower bound (the symmetric cut has smallest piece exactly A*). It also covers the uniqueness of that configuration up to rotation, and the bounds 0.19631515 < d < 0.19631516 and 0.0637440 < A*/π < 0.0637441.
  - For Theorem 2 it covers the lower bound ΣA_i² > π²/6 for every seven-piece cut and the sharpness of that bound (for every ε > 0 some seven-piece cut has ΣA_i² < π²/6 + ε), with the numerical constants proved inside Lean. That the limit must be the three diameters is proved in the text only.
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
