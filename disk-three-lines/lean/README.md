# Lean 4 formalization

A machine-checked proof of both sides of Theorems 1 and 2 in `../README.md`: for Theorem 1, the upper bound A* for every cut and the matching value A* for the symmetric cut; for Theorem 2, the lower bound π²/6 and its sharpness, in Lean 4 (v4.33.1) with Mathlib (v4.33.1).

## Build

```
lake exe cache get   # download the compiled Mathlib
lake build
```

`Disk7/Axioms.lean` prints the axioms used by every public theorem. Each one depends only on `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`.

## Main statements

The plane is `ℂ`, and areas are Lebesgue measure. The three lines are the side lines of a triangle with noncollinear vertices `v w z` in the open unit disk. The pieces are the regions `signRegion` where each barycentric coordinate of the triangle has a fixed strict sign, intersected with the closed unit disk.

The all-negative sign pattern is empty because the coordinates sum to 1, so exactly seven patterns remain (`card_sevenSigns`). Each of them has positive area (`signRegion_volume_pos`). The side lines are the zero sets of the coordinates (`side_line`). These regions are therefore the seven pieces of the cut, and the lines have measure zero.

`d` is the unique root in `(0, 1/2)` of `6√3 d² = 3(arccos d − d√(1−d²)) − π`, and `Astar = 3√3 d²`.

| Theorem | File | Statement |
| --- | --- | --- |
| `seven_region_bound` | `Signs.lean` | Upper bound: for every cut, the smallest of the seven pieces has area at most `Astar`. |
| `symV_min_eq` | `Attain.lean` | Matching lower bound: for the symmetric configuration `symV`, the smallest piece has area exactly `Astar`. |
| `seven_region_equality_set` | `Equality.lean` | If the smallest piece has area at least `Astar`, the vertex set is a rotation of the symmetric one. |
| `seven_region_equality` | `Equality.lean` | Under the same hypothesis, `v + w + z = 0` and `‖v‖ = ‖w‖ = ‖z‖ = 2d`. |
| `d_bounds_tight` | `Numerics.lean` | `0.19631515 < d < 0.19631516` |
| `Astar_div_pi_bounds_tight` | `Numerics.lean` | `0.0637440 < Astar/π < 0.0637441` |
| `seven_region_variance` | `Variance.lean` | Theorem 2, lower bound: for every cut, the sum of the squared areas of the seven pieces is greater than `π^2/6`. |
| `seven_region_variance_sharp` | `VarianceSharpness.lean` | Theorem 2, sharpness: for every `ε > 0` some seven-piece cut has sum of squared areas less than `π^2/6 + ε`. |

The intermediate steps are also stated as theorems:
- the wedge-area formula and its derivatives (`W.lean`, `Area.lean`);
- the concavity and Jensen step (`Jensen.lean`);
- the semiperimeter identity and the Heron bound (`Triangle.lean`);
- the slice comparison for corner pieces (`Pieces.lean`);
- for Theorem 2: the sign-moment identities (`VarianceAlgebra.lean`), the slice and vertex formulas (`VarianceSlice.lean`, `VarianceGeometry.lean`, `VarianceMeasure.lean`), the angle bounds and the bound on K (`VarianceAngles.lean`) and the numerical constants (`VarianceNumerics.lean`).
