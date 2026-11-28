import Disk7.Signs

noncomputable section

open Set Real MeasureTheory EuclideanGeometry
open scoped EuclideanGeometry InnerProductSpace

namespace Disk7

/-- Vertices of the centered equilateral triangle, starting on the positive imaginary axis. -/
def symV (k : Fin 3) : Plane :=
  ((2 * d : ℝ) : ℂ) * Complex.exp (((π / 2 + 2 * π * (k.val : ℝ) / 3 : ℝ) : ℂ) * Complex.I)

theorem symV_cartesian : symV =
    ![⟨0, 2*d⟩, ⟨-√3*d, -d⟩, ⟨√3*d, -d⟩] := by
  have re (k : Fin 3) : (symV k).re = 2*d * Real.cos (π / 2 + 2 * π * k.val / 3) := by
    simp only [symV, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have im (k : Fin 3) : (symV k).im = 2*d * Real.sin (π / 2 + 2 * π * k.val / 3) := by
    simp only [symV, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  funext k
  fin_cases k <;> apply Complex.ext <;>
    norm_num [re, im, show π / 2 + 2 * π / 3 = π / 6 + π by ring,
      show π / 2 + 2 * π * 2 / 3 = 2 * π - π / 6 by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      Real.cos_pi_div_six, Real.sin_pi_div_six] <;> ring

theorem symV_norm_lt_one (k : Fin 3) : ‖symV k‖ < 1 := by
  rw [symV, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [d_mem.1]),
    Complex.norm_exp_ofReal_mul_I, mul_one]
  linarith [d_mem.2]

private theorem symV_sum : symV 0 + symV 1 + symV 2 = 0 := by
  rw [symV_cartesian]
  apply Complex.ext <;> simp
  ring

private theorem symV_dist {i j : Fin 3} (h : i ≠ j) :
    dist (symV i) (symV j) = 2 * √3 * d := by
  have hd := d_mem.1
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, symV_cartesian]
  fin_cases i <;> fin_cases j <;> norm_num at h
  all_goals simp [Complex.sub_re, Complex.sub_im]
  all_goals ring_nf
  all_goals norm_num
  all_goals ring

/-- The law of cosines fixes the half-angle when all three sides have the same positive length. -/
theorem equilateral_halfAngle {v w z : Plane} {s : ℝ} (hs : 0 < s)
    (h₁ : dist v w = s) (h₂ : dist w z = s) (h₃ : dist z v = s) :
    halfAngle v w z = π / 6 := by
  have h := law_cos w v z
  rw [h₂, dist_comm w v, h₁, h₃] at h
  have hc : Real.cos (∠ w v z) = 1 / 2 := by
    apply mul_left_cancel₀ (mul_ne_zero hs.ne' hs.ne' : s*s ≠ 0)
    linarith only [h]
  have ha := Real.injOn_cos ⟨angle_nonneg .., angle_le_pi ..⟩
    (show π / 3 ∈ Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩)
    (hc.trans Real.cos_pi_div_three.symm)
  rw [halfAngle, ha]
  ring

theorem symV_noncollinear : Noncollinear (symV 0) (symV 1) (symV 2) := by
  have hd := d_mem.1
  have hs : 0 < 2 * √3 * d := by positivity
  have ha := equilateral_halfAngle hs (symV_dist (i := 1) (j := 0) (by decide))
    (symV_dist (i := 0) (j := 2) (by decide)) (symV_dist (i := 2) (j := 1) (by decide))
  unfold halfAngle at ha
  intro h
  rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mp h with h | h | h | h
  · exact (dist_pos.mp ((symV_dist (i := 0) (j := 1) (by decide)).symm ▸ hs)) h
  · exact (dist_pos.mp ((symV_dist (i := 2) (j := 1) (by decide)).symm ▸ hs)) h
  · linarith [pi_pos]
  · linarith [pi_pos]

/-- The displacement from the centroid to a vertex is the circumradius times its outward bisector. -/
theorem equilateral_bisector {v w z : Plane} (hn : Noncollinear v w z)
    (h₁ : dist v w = 2 * √3 * d) (h₂ : dist w z = 2 * √3 * d)
    (h₃ : dist z v = 2 * √3 * d) :
    (2*d) • bisector v w z = v - (1/3 : ℝ) • (v+w+z) := by
  have hd := d_mem.1
  have hs : 0 < 2 * √3 * d := by positivity
  have ha := equilateral_halfAngle hs h₁ h₂ h₃
  have e (x y : Plane) (he : dist x y = 2 * √3 * d) :
      (2 * √3 * d) • edge x y = x - y := by
    rw [← he, dist_eq_norm, edge, NormedSpace.norm_smul_normalize]
  have hb := congrArg ((2 * √3 * d) • ·) (bisector_identity hn)
  simp only [ha, Real.cos_pi_div_six, smul_add, smul_smul, e v w h₁,
    e v z ((dist_comm v z).trans h₃)] at hb
  have hscale : 2 * √3 * d * (2 * (√3 / 2)) = 3 * (2*d) := by
    nlinarith only [congrArg (· * d) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  rw [hscale, mul_smul] at hb
  calc
    _ = (1/3 : ℝ) • ((3:ℝ) • ((2*d) • bisector v w z)) := by rw [smul_smul]; norm_num
    _ = _ := by rw [hb]; module

private theorem symV_corner (i : Fin 3) :
    volume (cornerPiece (symV i) (symV (i+1)) (symV (i+2))) = ENNReal.ofReal Astar := by
  have hn : Noncollinear (symV i) (symV (i+1)) (symV (i+2)) := by
    fin_cases i
    · exact symV_noncollinear
    · exact symV_noncollinear.cycle
    · exact symV_noncollinear.cycle.cycle
  have hsum : symV i + symV (i+1) + symV (i+2) = 0 := by
    fin_cases i
    · exact symV_sum
    · change symV 1 + symV 2 + symV 0 = 0
      rw [add_comm, ← add_assoc, symV_sum]
    · change symV 2 + symV 0 + symV 1 = 0
      rw [add_assoc, add_comm, symV_sum]
  have h₁ := symV_dist (i := i) (j := i+1) (by omega)
  have h₂ := symV_dist (i := i+1) (j := i+2) (by omega)
  have h₃ := symV_dist (i := i+2) (j := i) (by omega)
  have hd := d_mem.1
  have ha := equilateral_halfAngle (by positivity) h₁ h₂ h₃
  have hv := equilateral_bisector hn h₁ h₂ h₃
  rw [hsum, smul_zero, sub_zero] at hv
  let b := axisDirection hn
  have hrot : rotation b ((2*d : ℝ) : ℂ) = symV i := by
    rw [rotation_apply, mul_comm]
    exact hv
  have hc : coordinates b (symV i) = (2*d, 0) := by
    change Complex.measurableEquivRealProd ((rotation b).symm (symV i)) = _
    rw [← hrot, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [cornerPiece, oppositeCone_eq_wedge hn, ha, orientedWedge, disk_eq_preimage b,
    ← preimage_inter, (coordinates_preserving b).measure_preimage_equiv, hc]
  exact (wedge_disk_volume ⟨by linarith, by linarith [d_mem.2]⟩ pi_six_mem).trans
    (congrArg ENNReal.ofReal G_two_d)

private theorem symV_triangle : triangleArea (symV 0) (symV 1) (symV 2) = Astar := by
  have hd := d_mem.1
  rw [symV_cartesian, triangleArea, det2, Astar]
  change |(-√3*d-0)*(-d-2*d) - (-d-2*d)*(√3*d-0)| / 2 = 3*√3*d^2
  rw [show (-√3*d-0)*(-d-2*d) - (-d-2*d)*(√3*d-0) = 6*√3*d^2 by ring,
    abs_of_nonneg (by positivity)]
  ring

/-- Reflection in the centroid sends each strict singleton region into the opposite edge region. -/
private theorem reflected_corner_le (b : AffineBasis (Fin 3) ℝ Plane)
    (hcenter : b 0 + b 1 + b 2 = 0) (i : Fin 3) :
    volume (signRegion b {i}) ≤ volume (signRegion b {i}ᶜ) := by
  have hweights : ∑ _j : Fin 3, (1/3 : ℝ) = 1 := by norm_num
  have hzero : ∑ j, (1/3 : ℝ) • b j = 0 := by
    rw [Fin.sum_univ_three, ← smul_add, ← smul_add, hcenter, smul_zero]
  have coord_zero (j : Fin 3) : b.coord j 0 = 1/3 := by
    rw [← hzero, ← Finset.univ.affineCombination_eq_linear_combination b _ hweights]
    exact b.coord_apply_combination_of_mem (Finset.mem_univ j) hweights
  have reflect (j : Fin 3) (p : Plane) : b.coord j (-p) = 2/3 - b.coord j p := by
    let f := b.coord j
    have diff (q : Plane) : f.linear (q - 0) = f q - f 0 := f.linearMap_vsub q 0
    have h₁ := diff p
    have h₂ := diff (-p)
    simp only [sub_zero, map_neg, f, coord_zero] at h₁ h₂
    linarith
  calc
    _ ≤ volume (Neg.neg ⁻¹' signRegion b {i}ᶜ) := by
      apply measure_mono
      rintro p ⟨hd, hp⟩
      have hi : 1 ≤ b.coord i p := by
        have hrest : ∑ j ∈ Finset.univ.erase i, b.coord j p ≤ 0 := by
          apply Finset.sum_nonpos
          intro j hj
          exact le_of_lt (by simpa [(Finset.mem_erase.mp hj).1] using hp j)
        linarith only [hrest, (Finset.sum_erase_add Finset.univ (fun j => b.coord j p)
          (Finset.mem_univ i)).trans (b.sum_coord_apply_eq_one p)]
      refine ⟨by simpa [unitDisk] using hd, fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        simp [reflect]
        linarith
      · have hjneg : b.coord j p < 0 := by simpa [hj] using hp j
        simp [hj, reflect]
        linarith
    _ = _ := Measure.measure_preimage_neg volume _

/-- Each of the seven pieces in the symmetric cut has at least the sharp area. -/
theorem symV_region_ge {s : Finset (Fin 3)} (hs : s ∈ sevenSigns) :
    ENNReal.ofReal Astar ≤ volume (signRegion (triangleBasis symV_noncollinear) s) := by
  let b := triangleBasis symV_noncollinear
  have hb (i : Fin 3) : b i = symV i := by fin_cases i <;> rfl
  have hc (i : Fin 3) : volume (signRegion b {i}) = ENNReal.ofReal Astar := by
    simp only [volume_signRegion_singleton, hb]
    exact symV_corner i
  have masks : ∀ s ∈ sevenSigns, s = Finset.univ ∨ (∃ i, s = {i}) ∨ ∃ i, s = {i}ᶜ := by decide
  change _ ≤ volume (signRegion b s)
  rcases masks s hs with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [volume_signRegion_univ, hb, hb, hb, volume_trianglePiece
      (symV_norm_lt_one 0) (symV_norm_lt_one 1) (symV_norm_lt_one 2), symV_triangle]
  · exact (hc i).ge
  · exact (hc i).ge.trans (reflected_corner_le b symV_sum i)

/-- The sharp upper bound is attained by the symmetric cut. -/
theorem symV_min_eq :
    sevenSigns.inf (fun s => volume (signRegion (triangleBasis symV_noncollinear) s)) =
      ENNReal.ofReal Astar := by
  exact le_antisymm (seven_region_bound symV_noncollinear
    (symV_norm_lt_one 0) (symV_norm_lt_one 1) (symV_norm_lt_one 2))
    (Finset.le_inf fun _ hs => symV_region_ge hs)

end Disk7
