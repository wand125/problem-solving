import Disk7.W

noncomputable section

open Real Set Filter ContinuousLinearMap
open scoped Topology

namespace Disk7

/-- Angles for which the level is attained in the open diameter. -/
def feasible (a : ℝ) : Set ℝ := {t | t ∈ angles ∧ a < 2 * t + sin (2 * t)}

def xi (a t : ℝ) : ℝ := Classical.epsilon (fun x => x ∈ Ioo (-1 : ℝ) 1 ∧ W x t = a)
def levelCos (a t : ℝ) : ℝ := xi a t * cos t

private theorem feasible_open (a : ℝ) : IsOpen (feasible a) :=
  isOpen_Ioo.inter (isOpen_lt (f := fun _ : ℝ => a) (g := fun t => 2 * t + sin (2 * t)) continuous_const (by fun_prop))

private theorem feasible_convex (a : ℝ) : Convex ℝ (feasible a) := by
  have hm : Monotone (fun t : ℝ => 2 * t + sin (2 * t)) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t => 2 + cos (2 * t) * 2)
    · intro t
      have h : HasDerivAt (fun v : ℝ => 2 * v) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      exact h.add h.sin
    · intro t
      change 0 ≤ 2 + cos (2 * t) * 2
      linarith [neg_one_le_cos (2 * t)]
  rw [convex_iff_ordConnected, ordConnected_iff]
  intro x hx y hy _ z hz
  exact ⟨⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩, hx.2.trans_le (hm hz.1)⟩

theorem xi_spec {a t : ℝ} (ha : 0 < a) (ht : t ∈ feasible a) :
    xi a t ∈ Ioo (-1 : ℝ) 1 ∧ W (xi a t) t = a := by
  apply Classical.epsilon_spec (p := fun x => x ∈ Ioo (-1 : ℝ) 1 ∧ W x t = a)
  apply intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 1)
      (continuous_W.comp (continuous_id.prodMk continuous_const)).continuousOn
  change W 1 t < a ∧ a < W (-1) t
  rw [W_one ht.1, W_neg_one ht.1]
  exact ⟨ha, ht.2⟩

private theorem eq_xi {a t x : ℝ} (ha : 0 < a) (ht : t ∈ feasible a)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (he : W x t = a) : x = xi a t :=
  (W_strictAntiOn ht.1).injOn (Ioo_subset_Icc_self hx)
    (Ioo_subset_Icc_self (xi_spec ha ht).1) (he.trans (xi_spec ha ht).2.symm)

/-- The local implicit graph agrees with the globally chosen, unique level root. -/
theorem hasDerivAt_xi {a t : ℝ} (ha : 0 < a) (ht : t ∈ feasible a) :
    HasDerivAt (xi a) (L (xi a t) t / (2 * sin t)) t := by
  let x := xi a t
  obtain ⟨hx, he⟩ := xi_spec ha ht
  let A := fun t x => smulRightL ℝ ℝ ℝ 1 (L x t ^ 2)
  let B := fun t x => smulRightL ℝ ℝ ℝ 1 (-2 * L x t * sin t)
  let w := fun t x => W x t
  have hn : ∀ᶠ v : ℝ × ℝ in 𝓝 (t, x), v.2 ∈ Ioo (-1 : ℝ) 1 :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hx)
  have dA : ∀ᶠ v : ℝ × ℝ in 𝓝 (t, x), HasFDerivAt (w · v.2) (A v.1 v.2) v.1 :=
    hn.mono fun v hv => (hasDerivAt_W_t hv v.1).hasFDerivAt
  have dB : ∀ᶠ v : ℝ × ℝ in 𝓝 (t, x), HasFDerivAt (w v.1 ·) (B v.1 v.2) v.2 :=
    hn.mono fun v hv => (hasDerivAt_W_x hv v.1).hasFDerivAt
  have cA : ContinuousAt ↿A (t, x) :=
    (smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp (by unfold L H; fun_prop)
  have cB : ContinuousAt ↿B (t, x) :=
    (smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp (by unfold L H; fun_prop)
  have hnB : -2 * L x t * sin t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (L_pos hx t).ne') (sin_pos ht.1).ne'
  have hB : (B t x).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hnB), rfl⟩
  let ψ := implicitFunctionOfBivariate dA dB cA cB hB
  have hlim : Tendsto ψ (𝓝 t) (𝓝 x) := tendsto_implicitFunctionOfBivariate dA dB cA cB hB
  have hlevel : ∀ᶠ s in 𝓝 t, W (ψ s) s = W x t :=
    eventually_apply_implicitFunctionOfBivariate dA dB cA cB hB
  have hagree : ψ =ᶠ[𝓝 t] xi a := by
    filter_upwards [hlevel, hlim (isOpen_Ioo.mem_nhds hx), (feasible_open a).mem_nhds ht]
      with s hs hsx hst using eq_xi ha hst hsx (hs.trans he)
  have hdiff : DifferentiableAt ℝ (xi a) t :=
    (hasStrictFDerivAt_implicitFunctionOfBivariate dA dB cA cB hB).hasFDerivAt.differentiableAt.congr_of_eventuallyEq
      hagree.symm
  have hconstant : (fun s => W (xi a s) s) =ᶠ[𝓝 t] fun _ => a :=
    Filter.Eventually.mono ((feasible_open a).mem_nhds ht) fun s hs => (xi_spec ha hs).2
  have hd := hasDerivAt_W_path hdiff.hasDerivAt (hasDerivAt_id t) hx
  have heq := hd.unique ((hasDerivAt_const t a).congr_of_eventuallyEq hconstant)
  apply hdiff.hasDerivAt.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (sin_pos ht.1).ne')).2
  apply mul_left_cancel₀ (L_pos hx t).ne'
  change -2 * L (xi a t) t * sin t * deriv (xi a) t + L (xi a t) t ^ 2 * 1 = 0 at heq
  linarith

private def slope (a t : ℝ) : ℝ :=
  (L (xi a t) t / 2) * (cos t / sin t) - xi a t * sin t

private theorem levelCos_deriv {a t : ℝ} (ha : 0 < a) (ht : t ∈ feasible a) :
    HasDerivAt (levelCos a) (slope a t) t := by
  apply ((hasDerivAt_xi ha ht).mul (hasDerivAt_cos t)).congr_deriv
  unfold slope
  ring

private theorem slope_deriv {a t : ℝ} (ha : 0 < a) (ht : t ∈ feasible a) :
    HasDerivAt (slope a)
      (-(15 / 16) * H (xi a t) t - (2 * L (xi a t) t - H (xi a t) t) ^ 2 / (16 * H (xi a t) t)
        - 3 / 4 * L (xi a t) t * (cos t / sin t) ^ 2) t := by
  let x := xi a t
  let h := H x t
  let l := L x t
  let s := sin t
  let c := cos t
  have hs : s ≠ 0 := (sin_pos ht.1).ne'
  have hh : h ≠ 0 := (H_pos (xi_spec ha ht).1 t).ne'
  have hxc : x * c = h - l := by dsimp [l, h, c, L]; ring
  have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq t
  have dx := hasDerivAt_xi ha ht
  have dy : HasDerivAt (fun v => xi a v * sin v) (h - l / 2) t := by
    apply (dx.mul (hasDerivAt_sin t)).congr_deriv
    change l / (2 * s) * s + x * c = _
    rw [hxc]; field_simp; ring
  have dr : 1 - (xi a t * sin t) ^ 2 ≠ 0 := (sqrt_pos.mp (H_pos (xi_spec ha ht).1 t)).ne'
  have dh : HasDerivAt (fun v => H (xi a v) v) (-(x * s) * (h - l / 2) / h) t := by
    apply (((dy.pow 2).const_sub 1).sqrt dr).congr_deriv
    change -(2 * (x * s) ^ (2 - 1 : ℕ) * (h - l / 2)) / (2 * h) = _
    ring
  have dl : HasDerivAt (fun v => L (xi a v) v) (x * s * l / (2 * h) - l * c / (2 * s)) t := by
    apply (dh.sub (dx.mul (hasDerivAt_cos t))).congr_deriv
    change -(x * s) * (h - l / 2) / h - (l / (2 * s) * c + x * -s) = _
    field_simp; ring
  have dcot : HasDerivAt (fun v => cos v / sin v) (-(1 / s ^ 2)) t := by
    apply ((hasDerivAt_cos t).div (hasDerivAt_sin t) hs).congr_deriv
    change (-s * s - c * c) / s ^ 2 = _
    rw [show -s * s - c * c = -1 by linarith [hsc]]
    ring
  apply (((dl.div_const 2).mul dcot).sub dy).congr_deriv
  change (x * s * l / (2 * h) - l * c / (2 * s)) / 2 * (c / s) +
    l / 2 * -(1 / s ^ 2) - (h - l / 2) = _
  change _ = -(15 / 16) * h - (2 * l - h) ^ 2 / (16 * h) - 3 / 4 * l * (c / s) ^ 2
  have hi : l / (2 * s ^ 2) = l / 2 * (1 + (c / s) ^ 2) := by
    field_simp
    linear_combination -l * hsc
  calc
    _ = (x * c) * l / (4 * h) - l / 4 * (c / s) ^ 2 - l / (2 * s ^ 2) - (h - l / 2) := by
      field_simp; ring
    _ = _ := by rw [hi, hxc]; field_simp; ring

theorem levelCos_second_deriv {a t : ℝ} (ha : 0 < a) (ht : t ∈ feasible a) :
    deriv (deriv (levelCos a)) t =
      -(15 / 16) * H (xi a t) t - (2 * L (xi a t) t - H (xi a t) t) ^ 2 / (16 * H (xi a t) t)
        - 3 / 4 * L (xi a t) t * (cos t / sin t) ^ 2 := by
  have he : deriv (levelCos a) =ᶠ[𝓝 t] slope a :=
    Filter.Eventually.mono ((feasible_open a).mem_nhds ht) fun s hs => (levelCos_deriv ha hs).deriv
  exact he.deriv_eq.trans (slope_deriv ha ht).deriv

theorem levelCos_strictConcaveOn {a : ℝ} (ha : 0 < a) :
    StrictConcaveOn ℝ (feasible a) (levelCos a) := by
  apply strictConcaveOn_of_deriv2_neg' (feasible_convex a)
    (fun t ht => (levelCos_deriv ha ht).continuousAt.continuousWithinAt)
  intro t ht
  change deriv (deriv (levelCos a)) t < 0
  rw [levelCos_second_deriv ha ht]
  have hp := H_pos (xi_spec ha ht).1 t
  have hl := L_pos (xi_spec ha ht).1 t
  have hsq : 0 ≤ (2 * L (xi a t) t - H (xi a t) t) ^ 2 / (16 * H (xi a t) t) := by positivity
  have hc : 0 ≤ 3 / 4 * L (xi a t) t * (cos t / sin t) ^ 2 := by positivity
  linarith

/-- Radius of the centered equilateral comparison triangle. -/
def comparisonRadius (x t : Fin 3 → ℝ) : ℝ := (2 / (3 * √3)) * ∑ i, x i * cos (t i)

theorem jensen_step {a : ℝ} {x t : Fin 3 → ℝ} (ha : 0 < a)
    (ht : ∀ i, 0 < t i) (hs : ∑ i, t i = π / 2)
    (hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) (hw : ∀ i, a ≤ W (x i) (t i)) :
    comparisonRadius x t ∈ Icc (-1 : ℝ) 1 ∧ a ≤ G (comparisonRadius x t) := by
  have ht' : ∀ i, t i ∈ angles := by
    intro i
    refine ⟨ht i, ?_⟩
    rw [Fin.sum_univ_three] at hs
    fin_cases i <;> dsimp <;> linarith [ht 0, ht 1, ht 2]
  have hf : ∀ i, t i ∈ feasible a := by
    intro i
    refine ⟨ht' i, ?_⟩
    rw [← W_neg_one (ht' i)]
    exact (hw i).trans_lt (W_strictAntiOn (ht' i) ⟨le_rfl, by norm_num⟩
      (Ioo_subset_Icc_self (hx i)) (hx i).1)
  let weights := fun _ : Fin 3 => (1 / 3 : ℝ)
  have hpos : ∀ i ∈ Finset.univ, 0 ≤ weights i := by intros; norm_num [weights]
  have hsum : ∑ i, weights i = 1 := by norm_num [weights]
  have hmean : ∑ i, weights i • t i = π / 6 := by
    simp only [weights, smul_eq_mul, ← Finset.mul_sum, hs]; ring
  have hm := (feasible_convex a).sum_mem hpos hsum (fun i _ => hf i)
  rw [hmean] at hm
  have hJ := (levelCos_strictConcaveOn ha).concaveOn.le_map_sum hpos hsum (fun i _ => hf i)
  have hC := strictConcaveOn_cos_Icc.concaveOn.le_map_sum hpos hsum
    (fun i _ => (show t i ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [ht i, pi_pos], (ht' i).2.le⟩))
  rw [hmean] at hJ hC
  simp only [weights, smul_eq_mul, ← Finset.mul_sum, levelCos, cos_pi_div_six] at hJ hC
  have hupper : (∑ i, x i * cos (t i)) ≤ ∑ i, xi a (t i) * cos (t i) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (cos_pos (ht' i)).le
    apply le_of_not_gt
    intro h
    have hlt := W_strictAntiOn (ht' i) (Ioo_subset_Icc_self (xi_spec ha (hf i)).1)
      (Ioo_subset_Icc_self (hx i)) h
    dsimp only at hlt
    rw [(xi_spec ha (hf i)).2] at hlt
    exact (hw i).not_gt hlt
  have hlower : -(∑ i, cos (t i)) ≤ ∑ i, x i * cos (t i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_right (hx i).1.le (cos_pos (ht' i)).le
  have hp : 0 < 3 * √3 := by positivity
  have heq : comparisonRadius x t = (2 * ∑ i, x i * cos (t i)) / (3 * √3) := by
    unfold comparisonRadius; ring
  have hux : comparisonRadius x t ≤ xi a (π / 6) := by
    rw [heq, div_le_iff₀ hp]
    linarith
  have hu : comparisonRadius x t ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨?_, hux.trans (xi_spec ha hm).1.2.le⟩
    rw [heq, le_div_iff₀ hp]
    linarith
  refine ⟨hu, ?_⟩
  rw [← (xi_spec ha hm).2]
  exact G_strictAntiOn.antitoneOn hu (Ioo_subset_Icc_self (xi_spec ha hm).1) hux

end Disk7
