import Disk7.Triangle
import Disk7.Area

noncomputable section

open Set Real MeasureTheory Complex NormedSpace
open scoped InnerProductSpace

namespace Disk7

def unitDisk : Set Plane := Metric.closedBall 0 1

def trianglePiece (v w z : Plane) : Set Plane := convexHull ℝ {v, w, z} ∩ unitDisk

theorem trianglePiece_eq {v w z : Plane} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    trianglePiece v w z = convexHull ℝ {v, w, z} := by
  apply inter_eq_left.mpr
  apply convexHull_min _ (convex_closedBall 0 1)
  rintro p (rfl | rfl | h)
  · simpa using hv.le
  · simpa using hw.le
  · have : p = z := h
    subst p
    simpa using hz.le

private def refTriangle : Set Plane := {u | 0 ≤ u.re ∧ 0 ≤ u.im ∧ u.re + u.im ≤ 1}

private theorem refTriangle_hull : convexHull ℝ ({0, 1, I} : Set Plane) = refTriangle := by
  apply Subset.antisymm
  · apply convexHull_min
    · rintro u (rfl | rfl | h)
      · norm_num [refTriangle]
      · norm_num [refTriangle]
      · have : u = I := h
        simp [this, refTriangle]
    · intro u hu v hv a b ha hb hab
      obtain ⟨hu₁,hu₂,hu₃⟩ := hu
      obtain ⟨hv₁,hv₂,hv₃⟩ := hv
      simp only [refTriangle, mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul]
      refine ⟨by positivity, by positivity, ?_⟩
      nlinarith only [hab, mul_le_mul_of_nonneg_left hu₃ ha, mul_le_mul_of_nonneg_left hv₃ hb]
  · rintro u ⟨hr,hi,hs⟩
    apply mem_convexHull_of_exists_fintype ![1 - u.re - u.im, u.re, u.im] (![0, 1, I] : Fin 3 → Plane)
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · intro i; fin_cases i <;> simp
    · apply Complex.ext <;> simp [Fin.sum_univ_three]

private theorem volume_refTriangle : volume refTriangle = ENNReal.ofReal (1 / 2) := by
  have heq : refTriangle = measurableEquivRealProd ⁻¹'
      verticalStrip 0 1 (fun _ => 0) (fun u => 1 - u) := by
    ext u
    change (0 ≤ u.re ∧ 0 ≤ u.im ∧ u.re + u.im ≤ 1) ↔ ((0 ≤ u.re ∧ u.re ≤ 1) ∧ 0 ≤ u.im ∧ u.im ≤ 1 - u.re)
    constructor <;> rintro ⟨h₁,h₂,h₃⟩
    · exact ⟨⟨h₁, by linarith⟩, h₂, by linarith⟩
    · exact ⟨h₁.1, h₂, by linarith⟩
  rw [heq, volume_preserving_equiv_real_prod.measure_preimage_equiv,
    volume_verticalStrip (a := 0) (b := 1) (lo := fun _ => 0) (hi := fun u => 1-u) (by norm_num) continuous_const (continuous_const.sub continuous_id)
      (fun u hu => sub_nonneg.mpr hu.2)]
  congr 1
  simp only [sub_zero, intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun u : ℝ => u) (continuous_const.intervalIntegrable ..)
    (continuous_id.intervalIntegrable ..), intervalIntegral.integral_const, integral_id, smul_eq_mul]
  norm_num

private def sideMap (e f : Plane) : Plane →ₗ[ℝ] Plane :=
  reLm.smulRight e + imLm.smulRight f

private theorem sideMap_det (e f : Plane) : LinearMap.det (sideMap e f) = det2 e f := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, sideMap, det2, reLm, imLm]
  ring

theorem volume_triangle (v w z : Plane) :
    volume (convexHull ℝ ({v, w, z} : Set Plane)) = ENNReal.ofReal (triangleArea v w z) := by
  let F := sideMap (w - v) (z - v)
  let A := (AffineEquiv.constVAdd ℝ Plane v).toAffineMap.comp F.toAffineMap
  have happ (u : Plane) : A u = v + F u := rfl
  have him : A '' ({0, 1, I} : Set Plane) = {v, w, z} := by
    simp [image_insert_eq, happ, F, sideMap, reLm, imLm]
  rw [← him, ← A.image_convexHull, refTriangle_hull]
  change volume ((fun u => v + F u) '' refTriangle) = _
  rw [← image_image (v + ·) F refTriangle, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    sideMap_det, volume_refTriangle, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  unfold triangleArea
  ring

theorem volume_trianglePiece {v w z : Plane} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    volume (trianglePiece v w z) = ENNReal.ofReal (triangleArea v w z) := by
  rw [trianglePiece_eq hv hw hz, volume_triangle]

/-- Coordinates with the given unit complex number as positive horizontal direction. -/
def coordinates (b : Circle) : Plane ≃ᵐ ℝ × ℝ :=
  (rotation b).symm.toHomeomorph.toMeasurableEquiv.trans measurableEquivRealProd

theorem coordinates_preserving (b : Circle) : MeasurePreserving (coordinates b) :=
  volume_preserving_equiv_real_prod.comp (rotation b).symm.measurePreserving

theorem coordinates_fst (b : Circle) (v : Plane) : (coordinates b v).1 = ⟪v, (b : Plane)⟫_ℝ := by
  change ((rotation b).symm v).re = _
  rw [rotation_symm, rotation_apply, Circle.coe_inv_eq_conj]
  change _ = ((b : Plane) * (starRingEnd ℂ) v).re
  simp [Complex.mul_re]

theorem disk_eq_preimage (b : Circle) : unitDisk = coordinates b ⁻¹' cartDisk := by
  ext u
  change u ∈ Metric.closedBall 0 1 ↔ ((rotation b).symm u).re ^ 2 + ((rotation b).symm u).im ^ 2 ≤ 1
  rw [Metric.mem_closedBall, dist_zero_right]
  have he := Complex.sq_norm_sub_sq_re ((rotation b).symm u)
  rw [LinearIsometryEquiv.norm_map] at he
  constructor
  · intro hu
    nlinarith only [he, sq_le_sq₀ (norm_nonneg u) (by norm_num : 0 ≤ (1:ℝ)) |>.2 hu]
  · intro hu
    nlinarith [sq_nonneg (‖u‖-1)]

def orientedWedge (b : Circle) (v : Plane) (t : ℝ) : Set Plane :=
  coordinates b ⁻¹' axisWedge (coordinates b v).1 (coordinates b v).2 t

theorem oriented_slice_le_W (b : Circle) {v : Plane} {t : ℝ} (hv : ‖v‖ < 1) (ht : t ∈ angles) :
    volume (orientedWedge b v t ∩ unitDisk) ≤ ENNReal.ofReal (W ⟪v, (b : Plane)⟫_ℝ t) := by
  have hx : (coordinates b v).1 ∈ Ioo (-1 : ℝ) 1 := by
    apply abs_lt.mp
    rw [coordinates_fst]
    exact (abs_real_inner_le_norm v b).trans_lt (by rwa [Circle.norm_coe, mul_one])
  rw [orientedWedge, disk_eq_preimage b, ← preimage_inter, (coordinates_preserving b).measure_preimage_equiv,
    ← coordinates_fst]
  exact slice_le_W hx ht _

/-- The nonnegative span of the two outward side directions, based at the vertex. -/
def oppositeCone {E : Type*} [AddCommGroup E] [Module ℝ E] (v w z : E) : Set E :=
  {p | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ p - v = a • (v - w) + b • (v - z)}

private theorem mem_oppositeCone_edges (v w z p : Plane) :
    p ∈ oppositeCone v w z ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ p-v = a • edge v w + b • edge v z := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    refine ⟨a * ‖v-w‖, b * ‖v-z‖, by positivity, by positivity, ?_⟩
    rwa [mul_smul, mul_smul, edge, edge, norm_smul_normalize, norm_smul_normalize]
  · rintro ⟨a,b,ha,hb,he⟩
    exact ⟨a * ‖v-w‖⁻¹, b * ‖v-z‖⁻¹, by positivity, by positivity, by
      simpa only [edge, NormedSpace.normalize, mul_smul] using he⟩

def cornerPiece (v w z : Plane) : Set Plane := oppositeCone v w z ∩ unitDisk

def axisDirection {v w z : Plane} (hn : Noncollinear v w z) : Circle :=
  ⟨bisector v w z, mem_sphere_zero_iff_norm.mpr (norm_bisector hn)⟩

private theorem span_iff {e f k : Plane} {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hcs : s ^ 2 + c ^ 2 = 1) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hadd : e + f = ((2*c : ℝ) : ℂ)) :
    (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ k = a • e + b • f) ↔ 0 ≤ k.re ∧ |k.im| ≤ k.re * (s / c) := by
  have hre : e.re + f.re = 2 * c := congrArg Complex.re hadd
  have him : e.im + f.im = 0 := congrArg Complex.im hadd
  have hfi : f.im = -e.im := by linarith
  have hfr : f.re = 2 * c - e.re := by linarith
  have h₁ := Complex.sq_norm_sub_sq_re e
  have h₂ := Complex.sq_norm_sub_sq_re f
  rw [he] at h₁
  rw [hf, hfi, neg_sq, hfr] at h₂
  have her : e.re = c := by
    apply mul_left_cancel₀ hc.ne'; nlinarith only [h₁,h₂]
  have hfr' : f.re = c := by linarith
  rw [her] at h₁
  have hei : |e.im| = s := (sq_eq_sq₀ (abs_nonneg _) hs.le).mp (by rw [sq_abs]; nlinarith only [h₁, hcs])
  have hei' : e.im ≠ 0 := abs_ne_zero.mp (hei.trans_ne hs.ne')
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul, her, hfr', hfi]
    constructor
    · positivity
    · rw [show a * e.im + b * -e.im = (a-b) * e.im by ring, abs_mul, hei]
      calc
        _ ≤ (a+b) * s := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hs.le
        _ = _ := by field_simp
  · rintro ⟨_,hk⟩
    have hh : |k.im / e.im| ≤ k.re / c := by
      rw [abs_div, hei, div_le_iff₀ hs]
      exact hk.trans_eq (by ring)
    obtain ⟨hlo,hhi⟩ := abs_le.mp hh
    refine ⟨(k.re/c + k.im/e.im)/2, (k.re/c - k.im/e.im)/2, by linarith, by linarith, ?_⟩
    apply Complex.ext <;> simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul, her, hfr', hfi] <;>
      field_simp [hc.ne', hei'] <;> ring

theorem oppositeCone_eq_wedge {v w z : Plane} (hn : Noncollinear v w z) :
    oppositeCone v w z = orientedWedge (axisDirection hn) v (halfAngle v w z) := by
  let b := axisDirection hn
  let R := (rotation b).symm
  let t := halfAngle v w z
  have hb : R (bisector v w z) = 1 := by
    apply (rotation b).injective
    change rotation b ((rotation b).symm _) = rotation b 1
    rw [LinearIsometryEquiv.apply_symm_apply, rotation_apply, mul_one]
    rfl
  have hsum : R (edge v w) + R (edge v z) = ((2 * Real.cos t : ℝ) : ℂ) := by
    rw [← map_add, ← bisector_identity hn, map_smul, hb]
    simp [t, real_smul]
  have he : ‖R (edge v w)‖ = 1 := (R.norm_map _).trans (norm_normalize (sub_ne_zero.mpr (ne₁₂_of_not_collinear hn)))
  have hf : ‖R (edge v z)‖ = 1 := (R.norm_map _).trans (norm_normalize (sub_ne_zero.mpr (ne₁₃_of_not_collinear hn)))
  ext p
  have hspan := span_iff (k := R (p-v)) (cos_pos (halfAngle_mem hn)) (sin_pos (halfAngle_mem hn))
    (Real.sin_sq_add_cos_sq t) he hf hsum
  rw [mem_oppositeCone_edges]
  change (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ p-v = a • edge v w + b • edge v z) ↔
    (R v).re ≤ (R p).re ∧ |(R p).im - (R v).im| ≤ ((R p).re - (R v).re) * Real.tan t
  rw [Real.tan_eq_sin_div_cos]
  simp only [map_sub, sub_re, sub_im, sub_nonneg] at hspan
  rw [← hspan]
  constructor
  · rintro ⟨a,b,ha,hb,hab⟩
    exact ⟨a,b,ha,hb,by simpa only [map_sub, map_add, map_smul] using congrArg R hab⟩
  · rintro ⟨a,b,ha,hb,hab⟩
    exact ⟨a,b,ha,hb,R.injective (by simpa only [map_sub, map_add, map_smul] using hab)⟩

theorem corner_volume_le_W {v w z : Plane} (hn : Noncollinear v w z) (hv : ‖v‖ < 1) :
    volume (cornerPiece v w z) ≤ ENNReal.ofReal (W (projection v w z) (halfAngle v w z)) := by
  rw [cornerPiece, oppositeCone_eq_wedge hn]
  exact oriented_slice_le_W (axisDirection hn) hv (halfAngle_mem hn)

end Disk7
