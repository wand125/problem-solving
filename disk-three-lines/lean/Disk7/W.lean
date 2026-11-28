import Mathlib

noncomputable section

open Real Set

namespace Disk7

/-- Half of an interior angle of a nondegenerate triangle. -/
def angles : Set ℝ := Ioo 0 (π / 2)

def beta (x t : ℝ) : ℝ := t - arcsin (x * sin t)
def H (x t : ℝ) : ℝ := √(1 - (x * sin t) ^ 2)
def L (x t : ℝ) : ℝ := H x t - x * cos t
def W (x t : ℝ) : ℝ := beta x t - x * sin (beta x t)
def G (u : ℝ) : ℝ := W u (π / 6)

theorem sin_pos {t : ℝ} (ht : t ∈ angles) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])

theorem cos_pos {t : ℝ} (ht : t ∈ angles) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩

theorem pi_six_mem : π / 6 ∈ angles := ⟨by positivity, by linarith [pi_pos]⟩

theorem mul_sin_mem {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    x * sin t ∈ Ioo (-1 : ℝ) 1 := by
  apply abs_lt.mp
  rw [abs_mul]
  calc
    |x| * |sin t| ≤ |x| * 1 := by gcongr; exact abs_sin_le_one _
    _ < 1 := by simpa using abs_lt.mpr hx

theorem H_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) : 0 < H x t := by
  obtain ⟨h₁, h₂⟩ := mul_sin_mem hx t
  exact sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)])

theorem H_sq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    H x t ^ 2 = 1 - (x * sin t) ^ 2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (H_pos hx t)).le

theorem L_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) : 0 < L x t := by
  have hs : (x * cos t) ^ 2 < H x t ^ 2 := by
    rw [H_sq hx]
    nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1),
      congrArg (fun z : ℝ => x ^ 2 * z) (sin_sq_add_cos_sq t)]
  exact sub_pos.mpr (lt_of_not_ge fun h => hs.not_ge (sq_le_sq' (by linarith [H_pos hx t]) h))

theorem sin_beta {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    sin (beta x t) = L x t * sin t := by
  obtain ⟨h₁, h₂⟩ := mul_sin_mem hx t
  rw [beta, sin_sub, cos_arcsin, sin_arcsin h₁.le h₂.le, L, H]
  ring

theorem cos_beta {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    cos (beta x t) = cos t * H x t + sin t * (x * sin t) := by
  obtain ⟨h₁, h₂⟩ := mul_sin_mem hx t
  rw [beta, cos_sub, cos_arcsin, sin_arcsin h₁.le h₂.le, H]

theorem one_sub_mul_cos_beta {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    1 - x * cos (beta x t) = H x t * L x t := by
  rw [cos_beta hx, L]
  nlinarith [H_sq hx t]

/-- Differentiate along an arbitrary parametrized path in the two variables. -/
theorem hasDerivAt_W_path {X T : ℝ → ℝ} {v dx dt : ℝ}
    (hX : HasDerivAt X dx v) (hT : HasDerivAt T dt v) (hx : X v ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s => W (X s) (T s))
      (-2 * L (X v) (T v) * sin (T v) * dx + L (X v) (T v) ^ 2 * dt) v := by
  obtain ⟨h₁, h₂⟩ := mul_sin_mem hx (T v)
  have hb := hT.sub ((hasDerivAt_arcsin h₁.ne' h₂.ne).comp v (hX.mul hT.sin))
  change HasDerivAt (fun s => beta (X s) (T s)) _ v at hb
  apply (hb.sub (hX.mul hb.sin)).congr_deriv
  symm
  have hrad : √(1 - (X v * sin (T v)) ^ 2) = H (X v) (T v) := rfl
  simp only [hrad]
  rw [sin_beta hx]
  have hH := (H_pos hx (T v)).ne'
  have hcos := one_sub_mul_cos_beta hx (T v)
  have hL : L (X v) (T v) = H (X v) (T v) - X v * cos (T v) := rfl
  field_simp
  linear_combination
    (dx * sin (T v) - dt * (H (X v) (T v) - X v * cos (T v))) * hcos -
    (-(dt * H (X v) (T v) * L (X v) (T v))) * hL

theorem hasDerivAt_W_x {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun y => W y t) (-2 * L x t * sin t) x := by
  simpa using hasDerivAt_W_path (hasDerivAt_id x) (hasDerivAt_const x t) hx

theorem hasDerivAt_W_t {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (W x) (L x t ^ 2) t := by
  simpa using hasDerivAt_W_path (hasDerivAt_const t x) (hasDerivAt_id t) hx

theorem continuous_W : Continuous (fun z : ℝ × ℝ => W z.1 z.2) := by
  unfold W beta
  fun_prop

theorem W_strictAntiOn {t : ℝ} (ht : t ∈ angles) :
    StrictAntiOn (fun x => W x t) (Icc (-1 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
  · exact (continuous_W.comp (continuous_id.prodMk continuous_const)).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_W_x hx t).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (L_pos hx t)) (sin_pos ht)

theorem W_one {t : ℝ} (ht : t ∈ angles) : W 1 t = 0 := by
  simp [W, beta, arcsin_sin (by linarith [ht.1, pi_pos] : -(π / 2) ≤ t) ht.2.le]

theorem W_neg_one {t : ℝ} (ht : t ∈ angles) : W (-1) t = 2 * t + sin (2 * t) := by
  simp [W, beta, arcsin_neg, arcsin_sin (by linarith [ht.1, pi_pos] : -(π / 2) ≤ t) ht.2.le,
    two_mul]

theorem G_strictAntiOn : StrictAntiOn G (Icc (-1 : ℝ) 1) := W_strictAntiOn pi_six_mem

end Disk7
