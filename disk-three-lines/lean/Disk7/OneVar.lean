import Disk7.W

noncomputable section

open Real Set

namespace Disk7

def equilateralArea (u : ℝ) : ℝ := (3 * √3 / 4) * u ^ 2

def RootEquation (z : ℝ) : Prop :=
  6 * √3 * z ^ 2 = 3 * (arccos z - z * √(1 - z ^ 2)) - π

theorem equilateralArea_strictMonoOn : StrictMonoOn equilateralArea (Icc 0 1) := by
  intro u hu v _ huv
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ huv hu.1 (by decide : 2 ≠ 0)) (by positivity)

private theorem crossing_iff {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2 : ℝ)) :
    equilateralArea (2 * z) = G (2 * z) ↔ RootEquation z := by
  have hm : (2 * z) * sin (π / 6) = z := by rw [sin_pi_div_six]; ring
  rw [equilateralArea, G, W, beta, hm, sin_sub, sin_pi_div_six, cos_pi_div_six,
    cos_arcsin, sin_arcsin (by linarith [hz.1] : -1 ≤ z) (by linarith [hz.2] : z ≤ 1),
    RootEquation, arccos_eq_pi_div_two_sub_arcsin]
  constructor <;> intro h <;> linarith

theorem existsUnique_root : ∃! z : ℝ, z ∈ Ioo 0 (1 / 2 : ℝ) ∧ RootEquation z := by
  let F := fun u : ℝ => equilateralArea u - G u
  have hc : Continuous F :=
    (by unfold equilateralArea; fun_prop : Continuous equilateralArea).sub
      (continuous_W.comp (continuous_id.prodMk continuous_const))
  have h0 : F 0 < 0 := by
    simp [F, equilateralArea, G, W, beta, pi_pos]
  have h1 : 0 < F 1 := by
    simp only [F, equilateralArea, G, W_one pi_six_mem, one_pow, mul_one, sub_zero]
    positivity
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hc.continuousOn (show 0 ∈ Icc (F 0) (F 1) from ⟨h0.le, h1.le⟩)
  have hu' : u ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hu.1.lt_of_ne (fun e => ?_), hu.2.lt_of_ne (fun e => ?_)⟩
    · exact h0.ne (e ▸ he)
    · exact h1.ne' (e ▸ he)
  have hz : u / 2 ∈ Ioo 0 (1 / 2 : ℝ) := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  have hF : StrictMonoOn F (Icc 0 1) := by
    intro a ha b hb hab
    exact sub_lt_sub (equilateralArea_strictMonoOn ha hb hab)
      (G_strictAntiOn ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hb.1], hb.2⟩ hab)
  refine ⟨u / 2, ⟨hz, (crossing_iff hz).mp ?_⟩, ?_⟩
  · rw [show 2 * (u / 2) = u by ring]
    exact sub_eq_zero.mp he
  · rintro z ⟨hzi, hze⟩
    have hm : 2 * z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
    have e := hF.injOn hm hu ((sub_eq_zero.mpr ((crossing_iff hzi).mpr hze)).trans he.symm)
    linarith

/-- The unique crossing, in the distance-to-line normalization of the proof. -/
def d : ℝ := Classical.choose existsUnique_root.exists
def Astar : ℝ := 3 * √3 * d ^ 2

theorem d_mem : d ∈ Ioo 0 (1 / 2 : ℝ) := (Classical.choose_spec existsUnique_root.exists).1
theorem d_equation : RootEquation d := (Classical.choose_spec existsUnique_root.exists).2

theorem G_two_d : G (2 * d) = Astar := by
  rw [← (crossing_iff d_mem).mpr d_equation, Astar, equilateralArea]
  ring

theorem one_variable_attains : min (equilateralArea (2 * d)) (G (2 * d)) = Astar := by
  rw [(crossing_iff d_mem).mpr d_equation, min_self, G_two_d]

theorem one_variable_max {u : ℝ} (hu : u ∈ Icc 0 1) :
    min (equilateralArea u) (G u) ≤ Astar := by
  have hm : 2 * d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [d_mem.1], by linarith [d_mem.2]⟩
  rcases le_total u (2 * d) with h | h
  · refine (min_le_left ..).trans ((equilateralArea_strictMonoOn.monotoneOn hu hm h).trans ?_)
    unfold equilateralArea Astar
    exact le_of_eq (by ring)
  · rw [← G_two_d]
    exact (min_le_right ..).trans (G_strictAntiOn.antitoneOn
      ⟨by linarith [hm.1], hm.2⟩ ⟨by linarith [hu.1], hu.2⟩ h)

end Disk7
