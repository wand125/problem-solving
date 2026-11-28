import Disk7.OneVar

noncomputable section

open Set Real

namespace Disk7

private def primitive (x : ℝ) : ℝ := arcsin x + x * √(1-x^2)

private theorem primitive_deriv {x : ℝ} (hx : x ∈ Icc 0 (1/2 : ℝ)) :
    HasDerivAt primitive (2 * √(1-x^2)) x := by
  have hpos : 0 < 1-x^2 := by linarith only [pow_le_pow_left₀ hx.1 hx.2 2]
  have hs := Real.sq_sqrt hpos.le
  have hn := (Real.sqrt_pos.mpr hpos).ne'
  apply ((hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).add
    ((hasDerivAt_id x).mul ((((hasDerivAt_id x).pow 2).const_sub 1).sqrt hpos.ne'))).congr_deriv
  dsimp
  field_simp
  nlinarith only [hs]

/-- Upper polynomial for the square root, expressed in the variable y = x². -/
private def radPoly (y : ℝ) : ℝ := 1-y/2-y^2/8-y^3/16

private theorem sqrt_bounds {y : ℝ} (hy : y ∈ Icc 0 (1/4 : ℝ)) :
    radPoly y - y^4/16 ≤ √(1-y) ∧ √(1-y) ≤ radPoly y := by
  have h₀ := hy.1
  have h₁ : y ≤ 1 := by linarith [hy.2]
  have hpow (n : ℕ) : y^n ≤ (1/4 : ℝ)^n := pow_le_pow_left₀ h₀ hy.2 _
  constructor
  · apply le_sqrt_of_sq_le
    have hpos : 0 ≤ 12-20*y-5*y^2-2*y^3-y^4 := by
      linarith only [hy.2, hpow 2, hpow 3, hpow 4]
    have he : 1-y - (radPoly y - y^4/16)^2 = y^4/256 * (12-20*y-5*y^2-2*y^3-y^4) := by
      unfold radPoly; ring
    exact sub_nonneg.mp (he ▸ mul_nonneg (by positivity) hpos)
  · apply (sqrt_le_left (by unfold radPoly; linarith only [h₁, hpow 2, hpow 3])).2
    have he : (radPoly y)^2 - (1-y) = y^4 * (5/64 + y/64 + y^2/256) := by
      unfold radPoly; ring
    exact sub_nonneg.mp (he ▸ (by positivity : 0 ≤ y^4 * (5/64 + y/64 + y^2/256)))

/-- The primitive of twice the upper square-root polynomial, vanishing at zero. -/
private def upperPoly (x : ℝ) : ℝ := 2*x - x^3/3 - x^5/20 - x^7/56

private theorem upperPoly_deriv (x : ℝ) : HasDerivAt upperPoly (2 * radPoly (x^2)) x := by
  have h := hasDerivAt_id x
  apply ((((h.const_mul 2).sub ((h.pow 3).div_const 3)).sub
    ((h.pow 5).div_const 20)).sub ((h.pow 7).div_const 56)).congr_deriv
  unfold radPoly
  simp only [id_eq]
  ring

private theorem lowerPoly_deriv (x : ℝ) :
    HasDerivAt (fun u => upperPoly u - u^9/72) (2 * (radPoly (x^2) - (x^2)^4/16)) x := by
  apply ((upperPoly_deriv x).sub (((hasDerivAt_id x).pow 9).div_const 72)).congr_deriv
  simp only [id_eq]
  ring

private theorem mono_on_half {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 (1/2 : ℝ), HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Icc 0 (1/2 : ℝ), 0 ≤ f' x) : MonotoneOn f (Icc 0 (1/2 : ℝ)) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hp x (interior_subset hx))

private theorem primitive_bounds {x : ℝ} (hx : x ∈ Icc 0 (1/2 : ℝ)) :
    upperPoly x - x^9/72 ≤ primitive x ∧ primitive x ≤ upperPoly x := by
  have hsq (z : ℝ) (hz : z ∈ Icc 0 (1/2 : ℝ)) : z^2 ∈ Icc 0 (1/4 : ℝ) :=
    ⟨sq_nonneg _, by linarith only [pow_le_pow_left₀ hz.1 hz.2 2]⟩
  have hlo := mono_on_half (fun z hz => (primitive_deriv hz).sub (lowerPoly_deriv z))
    (fun z hz => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (sqrt_bounds (hsq z hz)).1 (by norm_num)))
  have hhi := mono_on_half (fun z hz => (upperPoly_deriv z).sub (primitive_deriv hz))
    (fun z hz => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (sqrt_bounds (hsq z hz)).2 (by norm_num)))
  have h₀ : (0:ℝ) ∈ Icc 0 (1/2 : ℝ) := by constructor <;> norm_num
  have hl := hlo h₀ hx hx.1
  have hh := hhi h₀ hx hx.1
  have hP : primitive 0 = 0 := by simp [primitive]
  have hU : upperPoly 0 = 0 := by norm_num [upperPoly]
  simp only [Pi.sub_apply, hP, hU] at hl hh
  norm_num at hl hh
  exact ⟨by linarith, by linarith⟩

private theorem sqrt_three_bounds : (1.73205080 : ℝ) < √3 ∧ √3 < 1.73205082 := by
  constructor
  · apply (sq_lt_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    norm_num
  · apply (sq_lt_sq₀ (sqrt_nonneg _) (by norm_num)).mp
    norm_num

theorem d_bounds_tight : 0.19631515 < d ∧ d < 0.19631516 := by
  let F (x : ℝ) := 2*√3*x^2 + primitive x
  have hm : MonotoneOn F (Icc 0 (1/2 : ℝ)) := by
    have h := mono_on_half (fun _ hx => primitive_deriv hx) (fun _ _ => by positivity)
    intro x hx y hy hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy 2) (by positivity))
      (h hx hy hxy)
  have he : F d = π/6 := by
    have h := d_equation
    rw [RootEquation, arccos_eq_pi_div_two_sub_arcsin] at h
    dsimp [F, primitive]
    linarith only [h]
  have dm := Ioo_subset_Icc_self d_mem
  have lo : (0.19631515 : ℝ) ∈ Icc 0 (1/2 : ℝ) := by constructor <;> norm_num
  have hi : (0.19631516 : ℝ) ∈ Icc 0 (1/2 : ℝ) := by constructor <;> norm_num
  constructor
  · apply lt_of_not_ge
    intro hd
    have h := hm dm lo hd
    rw [he] at h
    have hval : F 0.19631515 < π/6 := calc
      _ ≤ 2 * 1.73205082 * 0.19631515^2 + upperPoly 0.19631515 := by
        dsimp only [F]
        gcongr
        · exact sqrt_three_bounds.2.le
        · exact (primitive_bounds lo).2
      _ < 3.14159265 / 6 := by norm_num [upperPoly]
      _ < _ := by linarith only [pi_gt_d20]
    exact h.not_gt hval
  · apply lt_of_not_ge
    intro hd
    have h := hm hi dm hd
    rw [he] at h
    have hval : π/6 < F 0.19631516 := calc
      _ < 3.14159266 / 6 := by linarith only [pi_lt_d20]
      _ < 2 * 1.73205080 * 0.19631516^2 + (upperPoly 0.19631516 - 0.19631516^9/72) := by
        norm_num [upperPoly]
      _ ≤ _ := by
        dsimp only [F]
        gcongr
        · exact sqrt_three_bounds.1.le
        · exact (primitive_bounds hi).1
    exact h.not_gt hval

theorem d_bounds : 0.196315 < d ∧ d < 0.196316 :=
  ⟨by linarith only [d_bounds_tight.1], by linarith only [d_bounds_tight.2]⟩

theorem Astar_div_pi_bounds_tight : 0.0637440 < Astar / π ∧ Astar / π < 0.0637441 := by
  have hd := d_mem.1
  constructor
  · apply (lt_div_iff₀ pi_pos).2
    calc
      0.0637440 * π < 0.0637440 * 3.14159266 := by linarith only [pi_lt_d20]
      _ < 3 * 1.73205080 * 0.19631515^2 := by norm_num
      _ ≤ Astar := by
        unfold Astar
        gcongr
        · exact sqrt_three_bounds.1.le
        · exact d_bounds_tight.1.le
  · apply (div_lt_iff₀ pi_pos).2
    calc
      Astar ≤ 3 * 1.73205082 * 0.19631516^2 := by
        unfold Astar
        gcongr
        · exact sqrt_three_bounds.2.le
        · exact d_bounds_tight.2.le
      _ < 0.0637441 * 3.14159265 := by norm_num
      _ < 0.0637441 * π := by linarith only [pi_gt_d20]

theorem Astar_div_pi_bounds : 0.063744 < Astar / π ∧ Astar / π < 0.063745 :=
  ⟨by linarith only [Astar_div_pi_bounds_tight.1], by linarith only [Astar_div_pi_bounds_tight.2]⟩

end Disk7
