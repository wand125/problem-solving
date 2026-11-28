import Disk7.W

noncomputable section

open Set Real EuclideanGeometry NormedSpace
open scoped InnerProductSpace EuclideanGeometry

namespace Disk7

/-- The complex plane, with its real Euclidean inner product. -/
abbrev Plane := ℂ

def Noncollinear (v w z : Plane) : Prop := ¬ Collinear ℝ ({v, w, z} : Set Plane)

theorem Noncollinear.cycle {v w z : Plane} (hn : Noncollinear v w z) : Noncollinear w z v := by
  unfold Noncollinear at *
  rwa [show ({w, z, v} : Set Plane) = {v, w, z} by ext; simp; tauto]

private theorem Noncollinear.swap {v w z : Plane} (hn : Noncollinear v w z) : Noncollinear w v z := by
  unfold Noncollinear at *
  rwa [Set.insert_comm]

def halfAngle (v w z : Plane) : ℝ := ∠ w v z / 2
def edge (v w : Plane) : Plane := NormedSpace.normalize (v - w)
def bisector (v w z : Plane) : Plane := NormedSpace.normalize (edge v w + edge v z)
def projection (v w z : Plane) : ℝ := ⟪v, bisector v w z⟫_ℝ
def semiperimeter (v w z : Plane) : ℝ := (dist v w + dist w z + dist z v) / 2
def halfAngles (v w z : Plane) : Fin 3 → ℝ := ![halfAngle v w z, halfAngle w z v, halfAngle z v w]
def projections (v w z : Plane) : Fin 3 → ℝ := ![projection v w z, projection w z v, projection z v w]

theorem halfAngle_mem {v w z : Plane} (hn : Noncollinear v w z) : halfAngle v w z ∈ angles := by
  exact ⟨half_pos (angle_pos_of_not_collinear hn.swap),
    div_lt_div_of_pos_right (angle_lt_pi_of_not_collinear hn.swap) (by norm_num)⟩

theorem sum_halfAngles {v w z : Plane} (hn : Noncollinear v w z) : ∑ i, halfAngles v w z i = π / 2 := by
  simp [Fin.sum_univ_three, halfAngles, halfAngle]
  linarith [angle_add_angle_add_angle_eq_pi z (ne₁₂_of_not_collinear hn)]

theorem norm_edge_sum {v w z : Plane} (hn : Noncollinear v w z) :
    ‖edge v w + edge v z‖ = 2 * cos (halfAngle v w z) := by
  have he : ‖edge v w‖ = 1 := norm_normalize (sub_ne_zero.mpr (ne₁₂_of_not_collinear hn))
  have hf : ‖edge v z‖ = 1 := norm_normalize (sub_ne_zero.mpr (ne₁₃_of_not_collinear hn))
  have ha : InnerProductGeometry.angle (edge v w) (edge v z) = ∠ w v z := by
    simp only [edge, InnerProductGeometry.angle_normalize_left, InnerProductGeometry.angle_normalize_right]
    change InnerProductGeometry.angle (v - w) (v - z) = InnerProductGeometry.angle (w - v) (z - v)
    rw [← neg_sub w v, ← neg_sub z v, InnerProductGeometry.angle_neg_neg]
  have h := norm_add_sq_real (edge v w) (edge v z)
  rw [he, hf, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one he hf, ha] at h
  have hd := cos_two_mul (halfAngle v w z)
  rw [show 2 * halfAngle v w z = ∠ w v z by unfold halfAngle; ring] at hd
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (cos_pos (halfAngle_mem hn)).le)).mp
  nlinarith

theorem bisector_identity {v w z : Plane} (hn : Noncollinear v w z) :
    (2 * cos (halfAngle v w z)) • bisector v w z = edge v w + edge v z := by
  rw [← norm_edge_sum hn]
  exact norm_smul_normalize _

theorem norm_bisector {v w z : Plane} (hn : Noncollinear v w z) : ‖bisector v w z‖ = 1 := by
  apply norm_normalize
  apply norm_ne_zero_iff.mp
  rw [norm_edge_sum hn]
  exact mul_ne_zero (by norm_num) (cos_pos (halfAngle_mem hn)).ne'

theorem projection_mem {v w z : Plane} (hn : Noncollinear v w z) (hv : ‖v‖ < 1) :
    projection v w z ∈ Ioo (-1 : ℝ) 1 := by
  apply abs_lt.mp
  have h := abs_real_inner_le_norm v (bisector v w z)
  rw [norm_bisector hn, mul_one] at h
  exact h.trans_lt hv

private theorem vertex_contribution {v w z : Plane} (hn : Noncollinear v w z) :
    2 * (projection v w z * cos (halfAngle v w z)) =
      ⟪v, edge v w⟫_ℝ + ⟪v, edge v z⟫_ℝ := by
  rw [← inner_add_right, ← bisector_identity hn, real_inner_smul_right, projection]
  ring

private theorem edge_contribution (v w : Plane) :
    ⟪v, edge v w⟫_ℝ + ⟪w, edge w v⟫_ℝ = dist v w := by
  rw [show edge w v = - edge v w by rw [edge, ← neg_sub v w, normalize_neg]; rfl,
    inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, edge, NormedSpace.normalize, real_inner_smul_right,
    real_inner_self_eq_norm_sq, dist_eq_norm]
  by_cases h : ‖v - w‖ = 0
  · simp [h]
  · field_simp

theorem semiperimeter_identity {v w z : Plane} (hn : Noncollinear v w z) :
    semiperimeter v w z = ∑ i, projections v w z i * cos (halfAngles v w z i) := by
  simp [semiperimeter, Fin.sum_univ_three, projections, halfAngles]
  linarith only [vertex_contribution hn, vertex_contribution hn.cycle, vertex_contribution hn.cycle.cycle,
    edge_contribution v w, edge_contribution w z, edge_contribution z v]

/-- Determinant of the two displacements in Cartesian coordinates. -/
def det2 (u v : Plane) : ℝ := u.re * v.im - u.im * v.re
def triangleArea (v w z : Plane) : ℝ := |det2 (w - v) (z - v)| / 2

theorem heron (v w z : Plane) :
    triangleArea v w z ^ 2 = semiperimeter v w z * (semiperimeter v w z - dist v w) *
      (semiperimeter v w z - dist w z) * (semiperimeter v w z - dist z v) := by
  calc
    _ = (4 * dist v w ^ 2 * dist z v ^ 2 -
        (dist v w ^ 2 + dist z v ^ 2 - dist w z ^ 2) ^ 2) / 16 := by
      simp only [triangleArea, div_pow, sq_abs, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
        det2, Complex.sub_re, Complex.sub_im]
      ring
    _ = _ := by unfold semiperimeter; ring

private theorem amgm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (by norm_num : 0 ≤ (3 : ℝ)⁻¹) (by norm_num : 0 ≤ (3 : ℝ)⁻¹) (by norm_num : 0 ≤ (3 : ℝ)⁻¹)
    ha hb hc (by norm_num)
  have h' := pow_le_pow_left₀ (by positivity) h 3
  have cube (v : ℝ) (hv : 0 ≤ v) : (v ^ (3 : ℝ)⁻¹) ^ (3 : ℕ) = v := by
    simpa using Real.rpow_inv_natCast_pow hv (by decide : 3 ≠ 0)
  rw [mul_pow, mul_pow, cube a ha, cube b hb, cube c hc] at h'
  linarith

theorem triangleArea_le (v w z : Plane) :
    triangleArea v w z ≤ semiperimeter v w z ^ 2 / (3 * √3) := by
  let p := semiperimeter v w z
  have hp : 0 ≤ p := by dsimp [p, semiperimeter]; positivity
  have ha : 0 ≤ p - dist v w := by
    dsimp [p, semiperimeter]; linarith [dist_triangle v z w, dist_comm v z, dist_comm z w]
  have hb : 0 ≤ p - dist w z := by
    dsimp [p, semiperimeter]; linarith [dist_triangle w v z, dist_comm v w, dist_comm z v]
  have hc : 0 ≤ p - dist z v := by
    dsimp [p, semiperimeter]; linarith [dist_triangle z w v, dist_comm z w, dist_comm v w]
  have ham := amgm_three ha hb hc
  rw [show p - dist v w + (p - dist w z) + (p - dist z v) = p by dsimp [p, semiperimeter]; ring] at ham
  have hT : 0 ≤ triangleArea v w z := by unfold triangleArea; positivity
  apply (le_div_iff₀ (by positivity)).2
  apply (sq_le_sq₀ (by positivity) (sq_nonneg _)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), heron]
  change p * (p - dist v w) * (p - dist w z) * (p - dist z v) * (3 ^ 2 * 3) ≤ (p ^ 2) ^ 2
  linarith only [mul_le_mul_of_nonneg_left ham hp]

end Disk7
