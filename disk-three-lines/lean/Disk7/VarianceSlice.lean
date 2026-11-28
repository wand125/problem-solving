import Disk7.Pieces

/-! Signed area of a disk slice and its ratio to the offset, extended continuously at zero. -/

noncomputable section
open Set Real MeasureTheory intervalIntegral

namespace Disk7.Variance

def chord (s : ℝ) := 2 * √(1-s^2)
def sliceF (h : ℝ) := 2 * ∫ s in 0..h, chord s
def ratio (h : ℝ) := 2 * ∫ s in (0:ℝ)..1, chord (s*h)

private theorem cont_chord : Continuous chord := by unfold chord; fun_prop

theorem sliceF_integral (h : ℝ) : sliceF h = 4 * ∫ s in 0..h, √(1-s^2) := by
  simp only [sliceF, chord, intervalIntegral.integral_const_mul]; ring

theorem sliceF_factor (h : ℝ) : sliceF h = h * ratio h := by
  have he := smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1) chord h
  simp only [smul_eq_mul, zero_mul, one_mul] at he
  unfold sliceF ratio; linarith only [congrArg (2 * ·) he]

theorem ratio_abs (h : ℝ) : ratio |h| = ratio h := by
  simp only [ratio, chord, mul_pow, sq_abs]

theorem ratio_antitone : AntitoneOn ratio (Ici 0) := by
  intro x hx y hy hxy
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono_on (by norm_num)
    ((cont_chord.comp (continuous_id.mul continuous_const)).intervalIntegrable ..)
    ((cont_chord.comp (continuous_id.mul continuous_const)).intervalIntegrable ..)
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  exact sub_le_sub_left (pow_le_pow_left₀ (mul_nonneg hs.1 hx)
    (mul_le_mul_of_nonneg_left hxy hs.1) 2) _

theorem ratio_zero : ratio 0 = 4 := by norm_num [ratio, chord, intervalIntegral.integral_const]

theorem ratio_bounds (h : ℝ) : 0 ≤ ratio h ∧ ratio h ≤ 4 := by
  refine ⟨mul_nonneg (by norm_num) (integral_nonneg (by norm_num) fun s _ => by
    unfold chord; positivity), ?_⟩
  rw [← ratio_zero, ← ratio_abs h]
  exact ratio_antitone (show (0:ℝ) ∈ Ici 0 by simp) (show |h| ∈ Ici 0 by exact abs_nonneg h) (abs_nonneg h)

theorem sliceF_mono : Monotone sliceF := by
  intro x y hxy
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he := integral_add_adjacent_intervals (μ := volume) (cont_chord.intervalIntegrable 0 x)
    (cont_chord.intervalIntegrable x y)
  linarith only [he, integral_nonneg (μ := volume) hxy (fun s _ => show 0 ≤ chord s by unfold chord; positivity)]

theorem sliceF_abs (h : ℝ) : sliceF |h| = |sliceF h| := by
  rw [sliceF_factor, sliceF_factor, abs_mul, abs_of_nonneg (ratio_bounds h).1, ratio_abs]

theorem sliceF_neg (h : ℝ) : sliceF (-h) = -sliceF h := by
  have he : ratio (-h) = ratio h := by rw [← ratio_abs (-h), abs_neg, ratio_abs]
  rw [sliceF_factor, sliceF_factor, he, neg_mul]

theorem sliceF_strictMonoOn : StrictMonoOn sliceF (Icc (-1:ℝ) 1) := by
  intro x hx y hy hxy
  let m := (x+y)/2
  have hm : x < m ∧ m < y := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hmneg : -1 < m := hx.1.trans_lt hm.1
  have hmpos : m < 1 := hm.2.trans_le hy.2
  have hrad : 0 < 1-m^2 := by nlinarith only [mul_pos (sub_pos.mpr hmpos) (sub_pos.mpr hmneg)]
  have hint := integral_pos hxy cont_chord.continuousOn
    (fun s _ => show 0 ≤ chord s by unfold chord; positivity)
    ⟨m, ⟨hm.1.le,hm.2.le⟩, mul_pos (by norm_num) (Real.sqrt_pos.mpr hrad)⟩
  have hadd := integral_add_adjacent_intervals (μ := volume) (cont_chord.intervalIntegrable 0 x)
    (cont_chord.intervalIntegrable x y)
  unfold sliceF; linarith only [hint,hadd]

private theorem integral_right : (∫ s in (0:ℝ)..1, chord s) = π/2 := by
  simpa only [chord, cos_pi_div_two, sin_pi_div_two, mul_zero, sub_zero] using
    integral_disk_chord (t := π/2) ⟨by positivity, by linarith [pi_pos]⟩

theorem sliceF_half : sliceF (1/2) = π/3 + √3/2 := by
  have he := integral_disk_chord (t := π/3) ⟨by positivity, by linarith [pi_pos]⟩
  rw [cos_pi_div_three, sin_pi_div_three] at he
  have hadd := integral_add_adjacent_intervals (μ := volume) (cont_chord.intervalIntegrable 0 (1/2))
    (cont_chord.intervalIntegrable (1/2) 1)
  change (∫ s in (1/2 : ℝ)..1, chord s) = _ at he
  rw [integral_right] at hadd
  unfold sliceF; linarith only [he,hadd]

/-- Area of the triangle-side half disk for an outward normal and signed offset. -/
theorem disk_side_area (n : Circle) {h : ℝ} (hh : h ∈ Icc (-1:ℝ) 1) :
    volume.real {p : Plane | p ∈ unitDisk ∧ (coordinates n p).1 ≤ h} = π/2 + sliceF h / 2 := by
  let cap := fun s : ℝ => √(1-s^2)
  have he : {p : Plane | p ∈ unitDisk ∧ (coordinates n p).1 ≤ h} =
      coordinates n ⁻¹' verticalStrip (-1) h (fun s => -cap s) cap := by
    rw [disk_eq_preimage n]
    ext p
    let u := (coordinates n p).1
    let v := (coordinates n p).2
    change (u^2+v^2 ≤ 1 ∧ u ≤ h) ↔ ((-1 ≤ u ∧ u ≤ h) ∧ -cap u ≤ v ∧ v ≤ cap u)
    constructor
    · rintro ⟨hd,hu⟩
      exact ⟨⟨by nlinarith [sq_nonneg v, sq_nonneg (u+1)],hu⟩,
        abs_le.mp (abs_le_sqrt (by linarith : v^2 ≤ 1-u^2))⟩
    · rintro ⟨⟨hu,hu'⟩,hl,hr⟩
      have hsq := sq_le_sq' hl hr
      have hu1 := hu'.trans hh.2
      rw [show (cap u)^2 = 1-u^2 from Real.sq_sqrt (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (show 0 ≤ u+1 by linarith)])] at hsq
      exact ⟨by linarith, hu'⟩
  have hm : (∫ s in (-1:ℝ)..0, chord s) = π/2 := by
    have he := integral_comp_neg (a := (0:ℝ)) (b := 1) chord
    simp only [chord, neg_sq, neg_zero] at he
    exact he.symm.trans integral_right
  have hadd := integral_add_adjacent_intervals (μ := volume) (cont_chord.intervalIntegrable (-1) 0)
    (cont_chord.intervalIntegrable 0 h)
  rw [measureReal_def, he, (coordinates_preserving n).measure_preimage_equiv,
    volume_verticalStrip hh.1 (lo := fun s => -cap s) (hi := cap) (by dsimp [cap]; fun_prop)
      (by dsimp [cap]; fun_prop) (fun s _ => neg_le_self (Real.sqrt_nonneg _))]
  simp only [sub_neg_eq_add, ← two_mul]
  change (ENNReal.ofReal (∫ s in (-1:ℝ)..h, chord s)).toReal = _
  rw [ENNReal.toReal_ofReal (integral_nonneg hh.1 fun s _ => by unfold chord; positivity),
    ← hadd, hm, sliceF]; ring

end Disk7.Variance
