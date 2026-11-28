import Disk7.Signs

/-! Signed side offsets in barycentric coordinates and their relations to the area and angle bisectors. -/

noncomputable section
open Set Real MeasureTheory EuclideanGeometry
open scoped EuclideanGeometry InnerProductSpace

namespace Disk7.Variance

abbrev Basis := AffineBasis (Fin 3) ℝ Plane

theorem cycle_sum {E : Type*} [AddCommMonoid E] (f : Fin 3 → E) (i : Fin 3) :
    f i + f (i+1) + f (i+2) = ∑ j, f j := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 1 + f 2 + f 0 = _; ac_rfl
  · change f 2 + f 0 + f 1 = _; ac_rfl

def angleAt (b : Basis) (i : Fin 3) := ∠ (b (i+1)) (b i) (b (i+2))
def side (b : Basis) (i : Fin 3) := dist (b (i+1)) (b (i+2))
def area (b : Basis) := triangleArea (b 0) (b 1) (b 2)
def altitude (b : Basis) (i : Fin 3) := 2 * area b / side b i
/-- The signed distance from zero to the side, positive on the triangle side. -/
def offset (b : Basis) (i : Fin 3) := altitude b i * b.coord i 0

theorem vertex_noncollinear (b : Basis) (i : Fin 3) :
    Noncollinear (b i) (b (i+1)) (b (i+2)) := by
  have he : (![b 0, b 1, b 2] : Fin 3 → Plane) = b := by funext j; fin_cases j <;> rfl
  have hn : Noncollinear (b 0) (b 1) (b 2) :=
    affineIndependent_iff_not_collinear_set.mp (he.symm ▸ b.ind)
  fin_cases i
  · exact hn
  · exact hn.cycle
  · exact hn.cycle.cycle

theorem angle_mem (b : Basis) (i : Fin 3) : angleAt b i ∈ Ioo 0 π := by
  have h := halfAngle_mem (vertex_noncollinear b i)
  simpa [angles, halfAngle, angleAt, div_lt_div_iff_of_pos_right, half_pos] using h

theorem sum_angles (b : Basis) : ∑ i, angleAt b i = π := by
  have h := sum_halfAngles (vertex_noncollinear b 0)
  simp only [Fin.sum_univ_three, halfAngles, halfAngle, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h
  change ∠ (b 1) (b 0) (b 2)/2 + ∠ (b 2) (b 1) (b 0)/2 + ∠ (b 0) (b 2) (b 1)/2 = π/2 at h
  rw [Fin.sum_univ_three]
  change ∠ (b 1) (b 0) (b 2) + ∠ (b 2) (b 1) (b 0) + ∠ (b 0) (b 2) (b 1) = _
  linarith only [h]

theorem sin_angle_pos (b : Basis) (i : Fin 3) : 0 < sin (angleAt b i) :=
  sin_pos_of_pos_of_lt_pi (angle_mem b i).1 (angle_mem b i).2

theorem side_pos (b : Basis) (i : Fin 3) : 0 < side b i :=
  dist_pos.mpr (b.ind.injective.ne (by omega))

theorem cyclic_area (b : Basis) (i : Fin 3) :
    triangleArea (b i) (b (i+1)) (b (i+2)) = area b := by
  unfold area triangleArea
  congr 2
  fin_cases i <;> simp [det2, Complex.sub_re, Complex.sub_im] <;> ring

private theorem inner_cart (p q : Plane) : ⟪p,q⟫_ℝ = p.re*q.re + p.im*q.im := by
  change (q * (starRingEnd ℂ) p).re = _
  simp [Complex.mul_re]; ring

theorem area_sine (b : Basis) (i : Fin 3) :
    2 * area b = sin (angleAt b i) * (dist (b i) (b (i+1)) * dist (b i) (b (i+2))) := by
  let u := b (i+1) - b i
  let v := b (i+2) - b i
  have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm u v
  have hg : ⟪u,u⟫_ℝ * ⟪v,v⟫_ℝ - ⟪u,v⟫_ℝ * ⟪u,v⟫_ℝ = det2 u v ^ 2 := by
    simp only [inner_cart, det2]; ring
  rw [hg, Real.sqrt_sq_eq_abs] at h
  rw [← cyclic_area b i, triangleArea, dist_comm (b i) (b (i+1)), dist_comm (b i) (b (i+2)),
    dist_eq_norm, dist_eq_norm]
  change 2 * (|det2 u v| / 2) = sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖)
  linarith only [h]

theorem area_pos (b : Basis) : 0 < area b := by
  have h := area_sine b 0
  have h₁ : 0 < dist (b 0) (b (0+1)) := dist_pos.mpr (b.ind.injective.ne (by decide))
  have h₂ : 0 < dist (b 0) (b (0+2)) := dist_pos.mpr (b.ind.injective.ne (by decide))
  linarith only [h, mul_pos (sin_angle_pos b 0) (mul_pos h₁ h₂)]

theorem altitude_pos (b : Basis) (i : Fin 3) : 0 < altitude b i :=
  div_pos (mul_pos (by norm_num) (area_pos b)) (side_pos b i)

/-- Barycentric displacement from the vertex, valid at the origin as well. -/
theorem displacement (b : Basis) (i : Fin 3) (p : Plane) :
    p - b i = b.coord (i+1) p • (b (i+1)-b i) + b.coord (i+2) p • (b (i+2)-b i) := by
  have hs := (cycle_sum (fun j => b.coord j p) i).trans (b.sum_coord_apply_eq_one p)
  have hp := (cycle_sum (fun j => b.coord j p • b j) i).trans (b.linear_combination_coord_eq_self p)
  conv_lhs => rw [← hp]
  rw [show b.coord i p = 1-b.coord (i+1) p-b.coord (i+2) p by linarith]
  module

/-- An outward unit normal whose horizontal coordinate cuts out the positive side. -/
theorem side_normal (b : Basis) (i : Fin 3) :
    ∃ n : Circle, ∀ p : Plane,
      (coordinates n p).1 = offset b i - altitude b i * b.coord i p := by
  let j := i+1
  let k := i+2
  let e := b k - b j
  let D := det2 e (b i-b j)
  have hD : |D| = 2 * area b := by
    rw [← cyclic_area b j]
    change |det2 (b k-b j) (b i-b j)| = 2 * (|det2 (b (j+1)-b j) (b (j+2)-b j)|/2)
    rw [show j+1 = k by dsimp [j,k]; omega, show j+2 = i by dsimp [j]; omega]
    ring
  have hDn : D ≠ 0 := abs_ne_zero.mp (hD.trans_ne (by positivity [area_pos b]))
  have he : ‖e‖ = side b i := norm_sub_rev .. |>.trans (dist_eq_norm ..).symm
  have detcoord (p : Plane) : det2 e (p-b j) = b.coord i p * D := by
    have h := displacement b j p
    rw [show j+1 = k by dsimp [j,k]; omega, show j+2 = i by dsimp [j]; omega] at h
    rw [h]
    simp only [D, det2, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, e]; ring
  let q : Plane := ⟨e.im, -e.re⟩
  have hq : ‖q‖ = side b i := by
    rw [← he]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Complex.sq_norm, Complex.normSq_apply, q, add_comm]
  let n := (altitude b i / D) • q
  have hn : ‖n‖ = 1 := by
    rw [norm_smul, hq, Real.norm_eq_abs, abs_div, abs_of_pos (altitude_pos b i), hD, altitude]
    field_simp [(area_pos b).ne', (side_pos b i).ne']
  let normal : Circle := ⟨n, mem_sphere_zero_iff_norm.mpr hn⟩
  refine ⟨normal, fun p => ?_⟩
  rw [coordinates_fst]
  change ⟪p, (altitude b i / D) • q⟫_ℝ = _
  rw [real_inner_smul_right, inner_cart, offset]
  have diff : p.re*q.re+p.im*q.im = (b.coord i 0-b.coord i p)*D := by
    have hp := detcoord p
    have hz := detcoord 0
    simp only [det2, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at hp hz
    dsimp only [q]
    linarith only [hp,hz]
  rw [diff]; field_simp

theorem offset_abs_le (b : Basis) (i : Fin 3) : |offset b i| ≤ ‖b (i+1)‖ := by
  obtain ⟨n,hn⟩ := side_normal b i
  have h := hn (b (i+1))
  rw [coordinates_fst, b.coord_apply_ne (by omega), mul_zero, sub_zero] at h
  rw [← h]
  simpa only [Circle.norm_coe, mul_one] using abs_real_inner_le_norm (b (i+1)) (n : Plane)

theorem offset_area (b : Basis) :
    area b = (∑ i, sin (angleAt b i) * offset b i)^2 /
      (2 * sin (angleAt b 0) * sin (angleAt b 1) * sin (angleAt b 2)) := by
  let a := fun i => sin (angleAt b i)
  let L := side b 0 / a 0
  have ha (i) : 0 < a i := sin_angle_pos b i
  have hL : 0 < L := div_pos (side_pos b 0) (ha 0)
  have hs (i) : side b i = L * a i := by
    change side b i = side b 0 / a 0 * a i
    rw [div_mul_eq_mul_div, eq_div_iff (ha 0).ne']
    fin_cases i
    · rfl
    · have h := law_sin (b 1) (b 0) (b 2)
      change dist (b 2) (b 0) * sin (∠ (b 1) (b 0) (b 2)) = dist (b 1) (b 2) * sin (∠ (b 2) (b 1) (b 0))
      simpa only [dist_comm, mul_comm] using h
    · have h := law_sin (b 0) (b 2) (b 1)
      change dist (b 0) (b 1) * sin (∠ (b 1) (b 0) (b 2)) = dist (b 1) (b 2) * sin (∠ (b 0) (b 2) (b 1))
      simpa only [dist_comm, mul_comm] using h.symm
  have hbase : 2 * area b = L^2 * (a 0 * a 1 * a 2) := by
    have h := area_sine b 0
    change 2 * area b = a 0 * (side b 2 * dist (b 0) (b 2)) at h
    rw [dist_comm (b 0) (b 2)] at h
    change 2 * area b = a 0 * (side b 2 * side b 1) at h
    rw [hs, hs] at h; linarith only [h]
  have hoff (i) : L * (a i * offset b i) = (2*area b) * b.coord i 0 := by
    rw [offset, altitude, hs]; field_simp [(ha i).ne', hL.ne']
  have hsum : L * ∑ i, a i * offset b i = 2 * area b := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hoff i), ← Finset.mul_sum,
      b.sum_coord_apply_eq_one, mul_one]
  change area b = _ / (2 * a 0 * a 1 * a 2)
  rw [eq_div_iff (by positivity [ha 0, ha 1, ha 2])]
  apply mul_left_cancel₀ (pow_ne_zero 2 hL.ne')
  change L^2 * (area b * (2 * a 0 * a 1 * a 2)) = L^2 * (∑ i, a i * offset b i)^2
  rw [← mul_pow, hsum]; linear_combination -(2 * area b) * hbase

/-- The sum of the two incident offsets is the bisector projection times twice the
sine of the half-angle. Squaring gives the coefficient needed at a small vertex. -/
theorem incident_offsets (b : Basis) (i : Fin 3) :
    (1-cos (angleAt b i)) * projection (b i) (b (i+1)) (b (i+2)) ^ 2 ≤
      offset b (i+1)^2 + offset b (i+2)^2 := by
  let v := b i
  let w := b (i+1)
  let z := b (i+2)
  let t := halfAngle v w z
  let u := bisector v w z
  let X := projection v w z
  let hn := vertex_noncollinear b i
  have ht : t ∈ angles := halfAngle_mem hn
  have hx : angleAt b i = 2*t := by unfold angleAt; dsimp [t,halfAngle,v,w,z]; ring
  have he : ‖edge v w‖ = 1 := NormedSpace.norm_normalize (sub_ne_zero.mpr (ne₁₂_of_not_collinear hn))
  have hf : ‖edge v z‖ = 1 := NormedSpace.norm_normalize (sub_ne_zero.mpr (ne₁₃_of_not_collinear hn))
  have hbal := congrArg (fun y => ⟪edge v w-edge v z,y⟫_ℝ) (bisector_identity hn)
  change ⟪edge v w-edge v z,(2*cos t) • u⟫_ℝ = ⟪edge v w-edge v z,edge v w+edge v z⟫_ℝ at hbal
  simp only [real_inner_smul_right, inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq,
    he,hf,one_pow, real_inner_comm (edge v z) (edge v w)] at hbal
  have heq : ⟪edge v w,u⟫_ℝ = ⟪edge v z,u⟫_ℝ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show 2*cos t * (⟪edge v w,u⟫_ℝ-⟪edge v z,u⟫_ℝ) = 0 by
      linarith only [hbal])).resolve_left (mul_ne_zero two_ne_zero (Disk7.cos_pos ht).ne')
  have hsum := congrArg (fun y => ⟪y,u⟫_ℝ) (bisector_identity hn)
  change ⟪(2*cos t) • u,u⟫_ℝ = ⟪edge v w+edge v z,u⟫_ℝ at hsum
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_bisector hn, inner_add_left] at hsum
  have hd {p : Plane} (h : ⟪edge v p,u⟫_ℝ = cos t) :
      ⟪p-v,u⟫_ℝ = -(dist v p * cos t) := by
    rw [← neg_sub v p, inner_neg_left, ← NormedSpace.norm_smul_normalize (v-p), real_inner_smul_left]
    change -(‖v-p‖ * ⟪edge v p,u⟫_ℝ) = _
    rw [h,dist_eq_norm]
  have hp := congrArg (fun y => ⟪y,u⟫_ℝ) (displacement b i 0)
  change ⟪0-v,u⟫_ℝ = ⟪b.coord (i+1) 0 • (w-v) + b.coord (i+2) 0 • (z-v),u⟫_ℝ at hp
  simp only [zero_sub, inner_neg_left, inner_add_left, real_inner_smul_left,
    hd (p := w) (by linarith only [heq,hsum]), hd (p := z) (by linarith only [heq,hsum])] at hp
  change -X = _ at hp
  have hj : side b (i+1) = dist v z := by
    dsimp [side,v,z]; rw [show i+1+1=i+2 by omega,show i+1+2=i by omega,dist_comm]
  have hk : side b (i+2) = dist v w := by
    dsimp [side,v,w]; rw [show i+2+1=i by omega,show i+2+2=i+1 by omega]
  have haw : altitude b (i+1) = dist v w * sin (angleAt b i) := by
    rw [altitude, div_eq_iff (side_pos b _).ne', hj, area_sine b i]; ring
  have haz : altitude b (i+2) = dist v z * sin (angleAt b i) := by
    rw [altitude, div_eq_iff (side_pos b _).ne', hk, area_sine b i]; ring
  have ho : offset b (i+1) + offset b (i+2) = 2*sin t * X := by
    rw [offset,offset,haw,haz,hx,sin_two_mul]
    linear_combination (2*sin t) * hp
  rw [hx, Real.cos_two_mul_eq_one_sub]
  change (1-(1-2*sin t^2))*X^2 ≤ _
  nlinarith only [congrArg (· ^ 2) ho, sq_nonneg (offset b (i+1)-offset b (i+2))]

end Disk7.Variance
