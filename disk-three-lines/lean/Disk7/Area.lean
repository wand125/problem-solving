import Disk7.W

noncomputable section

open Real Set MeasureTheory intervalIntegral

namespace Disk7

def cartDisk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

def axisWedge (x y t : ℝ) : Set (ℝ × ℝ) :=
  {p | x ≤ p.1 ∧ |p.2 - y| ≤ (p.1 - x) * tan t}

/-- A closed region specified by its vertical intervals. Empty intervals are allowed. -/
def verticalStrip (a b : ℝ) (lo hi : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}

private theorem strip_lintegral (a b : ℝ) {lo hi : ℝ → ℝ}
    (hl : Continuous lo) (hh : Continuous hi) :
    volume (verticalStrip a b lo hi) = ∫⁻ u in Icc a b, ENNReal.ofReal (hi u - lo u) := by
  classical
  have hm : MeasurableSet (verticalStrip a b lo hi) :=
    (measurable_fst measurableSet_Icc).inter
      ((measurableSet_le (hl.measurable.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hh.measurable.comp measurable_fst)))
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Icc a b
  · rw [indicator_of_mem hu, show Prod.mk u ⁻¹' verticalStrip a b lo hi = Icc (lo u) (hi u) by
      ext v; change (u ∈ Icc a b ∧ v ∈ Icc _ _) ↔ _; simp only [hu, true_and], Real.volume_Icc]
  · rw [indicator_of_notMem hu, show Prod.mk u ⁻¹' verticalStrip a b lo hi = ∅ by
      ext v; change (u ∈ Icc a b ∧ v ∈ Icc _ _) ↔ False; simp only [hu, false_and], measure_empty]

theorem volume_verticalStrip {a b : ℝ} (hab : a ≤ b) {lo hi : ℝ → ℝ}
    (hl : Continuous lo) (hh : Continuous hi) (hle : ∀ u ∈ Icc a b, lo u ≤ hi u) :
    volume (verticalStrip a b lo hi) = ENNReal.ofReal (∫ u in a..b, hi u - lo u) := by
  rw [strip_lintegral a b hl hh, integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply (ofReal_integral_eq_lintegral_ofReal ((hh.sub hl).continuousOn.integrableOn_compact isCompact_Icc) _).symm
  exact (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun u hu => sub_nonneg.mpr (hle u hu))

private def cap (u : ℝ) : ℝ := √(1 - u ^ 2)
private def width (x t u : ℝ) : ℝ := (u - x) * tan t

private theorem wedge_eq_strip {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (y t : ℝ) :
    axisWedge x y t ∩ cartDisk = verticalStrip x 1
      (fun u => max (y - width x t u) (-(cap u))) (fun u => min (y + width x t u) (cap u)) := by
  ext ⟨u,v⟩
  change ((x ≤ u ∧ |v - y| ≤ width x t u) ∧ u ^ 2 + v ^ 2 ≤ 1) ↔
    ((x ≤ u ∧ u ≤ 1) ∧ max (y - width x t u) (-cap u) ≤ v ∧ v ≤ min (y + width x t u) (cap u))
  rw [abs_le, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hu,h₁,h₂⟩, hd⟩
    have h := abs_le.mp (abs_le_sqrt (by linarith : v ^ 2 ≤ 1 - u ^ 2))
    exact ⟨⟨hu, by nlinarith [sq_nonneg v, sq_nonneg (u-1)]⟩, ⟨by linarith, h.1⟩, by linarith, h.2⟩
  · rintro ⟨⟨hu,hu'⟩,⟨h₁,h₂⟩,h₃,h₄⟩
    have hd : 0 ≤ 1 - u ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 1 by linarith [hx.1])]
    have hsq := sq_le_sq' h₂ h₄
    rw [cap, sq_sqrt hd] at hsq
    exact ⟨⟨hu, by linarith, by linarith⟩, by linarith⟩

private theorem centered_strip {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    axisWedge x 0 t ∩ cartDisk = verticalStrip x 1
      (fun u => -min (width x t u) (cap u)) (fun u => min (width x t u) (cap u)) := by
  rw [wedge_eq_strip hx]
  simp only [zero_sub, zero_add, max_neg_neg]

/-- Translating the apex perpendicular to the axis can only shorten each disk section. -/
theorem slice_centering {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (y t : ℝ) :
    volume (axisWedge x y t ∩ cartDisk) ≤ volume (axisWedge x 0 t ∩ cartDisk) := by
  rw [wedge_eq_strip hx, centered_strip hx, strip_lintegral, strip_lintegral]
  · apply lintegral_mono
    intro u
    apply ENNReal.ofReal_le_ofReal
    rcases le_total (width x t u) (cap u) with h | h
    · rw [min_eq_left h]
      linarith only [min_le_left (y + width x t u) (cap u), le_max_left (y - width x t u) (-cap u)]
    · rw [min_eq_right h]
      linarith only [min_le_right (y + width x t u) (cap u), le_max_right (y - width x t u) (-cap u)]
  all_goals unfold width cap; fun_prop

private theorem beta_mem {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ angles) :
    beta x t ∈ Ioo 0 π := by
  have h := (arcsin_lt_iff_lt_sin (Ioo_subset_Icc_self (mul_sin_mem hx t))
    ⟨by linarith [ht.1, pi_pos], ht.2.le⟩).2
    (show x * sin t < sin t by simpa using mul_lt_mul_of_pos_right hx.2 (sin_pos ht))
  exact ⟨sub_pos.mpr h, by unfold beta; linarith [ht.2, neg_pi_div_two_le_arcsin (x * sin t)]⟩

private theorem meet_x {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    cos (beta x t) = x + L x t * cos t := by
  rw [cos_beta hx, L]
  linear_combination x * sin_sq_add_cos_sq t

private theorem meet_width {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ angles) :
    width x t (cos (beta x t)) = sin (beta x t) := by
  rw [width, meet_x hx, sin_beta hx, tan_eq_sin_div_cos]
  field_simp [(cos_pos ht).ne']; ring

/-- Compare the two section heights by factoring the ray–circle intersection quadratic. -/
private theorem height_comparison {x t u : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ angles)
    (hu : u ∈ Icc x 1) :
    (u ≤ cos (beta x t) → width x t u ≤ cap u) ∧
    (cos (beta x t) ≤ u → cap u ≤ width x t u) := by
  let r := (u - x) / cos t
  let l := L x t
  have hc := cos_pos ht
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hu.1) hc.le
  have hu' : u = x + r * cos t := by dsimp [r]; field_simp; ring
  have hw : width x t u = r * sin t := by dsimp [r, width]; rw [tan_eq_sin_div_cos]; ring
  have hl : 0 < l := L_pos hx t
  have hneg : -x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hop := L_pos hneg t
  have hsum : 0 < r + l + 2 * x * cos t := by
    dsimp [l, L, H] at *
    simp only [neg_mul, neg_sq] at hop
    linarith
  have htrig := sin_sq_add_cos_sq t
  have hroot : (x + l * cos t) ^ 2 + (l * sin t) ^ 2 = 1 := by
    rw [← meet_x hx, ← sin_beta hx]
    linarith [sin_sq_add_cos_sq (beta x t)]
  have hfactor : u ^ 2 + width x t u ^ 2 - 1 = (r - l) * (r + l + 2 * x * cos t) := by
    rw [hw, hu']
    linear_combination hroot + (r ^ 2 - l ^ 2) * htrig
  have hwidth : 0 ≤ width x t u := hw ▸ mul_nonneg hr (sin_pos ht).le
  rw [meet_x hx]
  constructor
  · intro hh
    have hrl : r ≤ l := (le_of_mul_le_mul_right (by linarith only [hh, hu'] : r * cos t ≤ l * cos t) hc)
    apply le_sqrt_of_sq_le
    nlinarith only [hfactor, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrl) hsum.le]
  · intro hh
    have hlr : l ≤ r := (le_of_mul_le_mul_right (by linarith only [hh, hu'] : l * cos t ≤ r * cos t) hc)
    apply (sqrt_le_left hwidth).2
    nlinarith only [hfactor, mul_nonneg (sub_nonneg.mpr hlr) hsum.le]

private theorem integral_cap {b : ℝ} (hb : b ∈ Icc 0 π) :
    (∫ u in cos b..1, 2 * cap u) = b - sin b * cos b := by
  have hsub := integral_comp_mul_deriv (a := 0) (b := b) (g := cap)
    (fun u _ => hasDerivAt_cos u) continuous_sin.neg.continuousOn (by unfold cap; fun_prop)
  have hrew : (∫ u in (0 : ℝ)..b, cap (cos u) * -sin u) = ∫ u in (0 : ℝ)..b, -(sin u ^ 2) := by
    apply integral_congr
    intro u hu
    rw [uIcc_of_le hb.1] at hu
    change cap (cos u) * -sin u = _
    rw [cap, ← sin_eq_sqrt_one_sub_cos_sq hu.1 (hu.2.trans hb.2)]
    ring
  simp only [Function.comp_apply] at hsub
  rw [hrew, cos_zero, intervalIntegral.integral_neg, integral_sin_sq, sin_zero, cos_zero] at hsub
  rw [intervalIntegral.integral_const_mul, integral_symm]
  linarith

theorem wedge_disk_volume {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ angles) :
    volume (axisWedge x 0 t ∩ cartDisk) = ENNReal.ofReal (W x t) := by
  let q := cos (beta x t)
  have hxq : x ≤ q := by
    dsimp [q]; rw [meet_x hx]; linarith [mul_pos (L_pos hx t) (cos_pos ht)]
  have hq : q ≤ 1 := cos_le_one _
  have hc : Continuous (fun u => min (width x t u) (cap u)) := by unfold width cap; fun_prop
  have hnn (u : ℝ) (hu : u ∈ Icc x 1) : 0 ≤ min (width x t u) (cap u) :=
    le_min (mul_nonneg (sub_nonneg.mpr hu.1) (tan_pos_of_pos_of_lt_pi_div_two ht.1 ht.2).le) (sqrt_nonneg _)
  rw [centered_strip hx, volume_verticalStrip (lo := fun u => -min (width x t u) (cap u)) hx.2.le hc.neg hc
    (fun u hu => neg_le_self (hnn u hu))]
  congr 1
  simp only [sub_neg_eq_add, ← two_mul]
  have cint : Continuous (fun u => 2 * min (width x t u) (cap u)) := continuous_const.mul hc
  rw [← integral_add_adjacent_intervals (cint.intervalIntegrable x q) (cint.intervalIntegrable q 1)]
  have hleft : (∫ u in x..q, 2 * min (width x t u) (cap u)) = ∫ u in x..q, 2 * width x t u := by
    apply integral_congr
    intro u hu
    rw [uIcc_of_le hxq] at hu
    dsimp only
    rw [min_eq_left ((height_comparison hx ht ⟨hu.1, hu.2.trans hq⟩).1 hu.2)]
  have hright : (∫ u in q..1, 2 * min (width x t u) (cap u)) = ∫ u in q..1, 2 * cap u := by
    apply integral_congr
    intro u hu
    rw [uIcc_of_le hq] at hu
    dsimp only
    rw [min_eq_right ((height_comparison hx ht ⟨hxq.trans hu.1, hu.2⟩).2 hu.1)]
  have htri : (∫ u in x..q, 2 * width x t u) = (q - x) * width x t q := by
    simp only [width, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun u : ℝ => u) (g := fun _ : ℝ => x)
        (continuous_id.intervalIntegrable x q) (continuous_const.intervalIntegrable x q),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hleft, hright, htri, meet_width hx ht, integral_cap (Ioo_subset_Icc_self (beta_mem hx ht))]
  unfold W
  dsimp [q]
  ring

theorem slice_le_W {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ angles) (y : ℝ) :
    volume (axisWedge x y t ∩ cartDisk) ≤ ENNReal.ofReal (W x t) :=
  (slice_centering hx y t).trans_eq (wedge_disk_volume hx ht)

/-- Integral of the vertical chord length from a circle abscissa to the disk boundary. -/
theorem integral_disk_chord {t : ℝ} (ht : t ∈ Icc 0 π) :
    (∫ u in cos t..1, 2 * √(1-u^2)) = t - sin t * cos t := integral_cap ht

end Disk7
