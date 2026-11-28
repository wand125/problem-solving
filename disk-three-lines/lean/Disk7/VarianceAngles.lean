import Disk7.VarianceNumerics

/-! Derivative ordering for the angular factor and its maximum on the constrained angle region. -/

noncomputable section
open Set Real

namespace Disk7.Variance

def gSlope (x : ℝ) := (cos x - 6) / sin x ^ 2

private theorem g_deriv {x : ℝ} (hx : x ∈ Ioo 0 π) : HasDerivAt g (gSlope x) x := by
  have hs := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  apply ((((hasDerivAt_cos x).const_mul 6).sub_const 1).div (hasDerivAt_sin x) hs).congr_deriv
  unfold gSlope
  apply congrArg (· / sin x ^ 2)
  nlinarith only [sin_sq_add_cos_sq x]

/-- Order of the two derivatives when the third angle is at least 26 degrees. -/
theorem slope_order {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hz : deg 26 ≤ z) (hsum : x+y+z = π) : gSlope x ≤ gSlope y := by
  have h0 : 0 < deg 26 := by unfold deg; positivity
  have hz0 := h0.trans_le hz
  have hy := hx.trans_le hxy
  let u := cos ((x+y)/2)
  let v := cos ((y-x)/2)
  have hu : sin (deg 13) ≤ u := by
    unfold u
    rw [← sin_pi_div_two_sub]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> unfold deg at * <;> linarith [pi_pos]
  have huv : u ≤ v := by
    apply cos_le_cos_of_nonneg_of_le_pi <;> linarith
  have hu0 : 1/6 < u := fixed_sines.2.2.trans_le hu
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := cos_le_one _
  have hab : cos x + cos y = 2*u*v := by
    rw [cos_add_cos,show (x-y)/2 = -((y-x)/2) by ring,cos_neg]
  have hab' : 1 + cos x*cos y = u^2+v^2 := by
    have h := two_mul_cos_mul_cos y x
    rw [show y-x=2*((y-x)/2) by ring, show y+x=2*((x+y)/2) by ring, cos_two_mul,cos_two_mul] at h
    dsimp only [u,v]; linarith only [h]
  have hcoef : 1+cos x*cos y ≤ 6*(cos x+cos y) := by
    rw [hab,hab']
    nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ u) huv 2,
      mul_nonneg hv0 (sub_nonneg.mpr hv1), mul_nonneg hv0 (sub_nonneg.mpr hu0.le)]
  have hcos : cos y ≤ cos x := cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith) hxy
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy (by linarith)
  rw [gSlope,gSlope,div_le_div_iff₀ (sq_pos_of_pos hsx) (sq_pos_of_pos hsy)]
  rw [sin_sq, sin_sq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hcos) (sub_nonneg.mpr hcoef)]

private def blend (x y t : ℝ) := (1-t)*x+t*y

private theorem blend_le {x y u v t : ℝ} (hxy : x ≤ y) (huv : u ≤ v) (ht : t ∈ Icc 0 1) :
    blend x u t ≤ blend y v t :=
  add_le_add (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left huv ht.1)

private theorem blend_deriv (x y t : ℝ) : HasDerivAt (blend x y) (y-x) t := by
  apply ((((hasDerivAt_id t).const_sub 1).mul_const x).add ((hasDerivAt_id t).mul_const y)).congr_deriv
  ring

/-- Along the segment to the extremal triple, the smallest angle decreases and
the largest increases. The middle derivative cancels these two transfers. -/
theorem angle_sum_bound {x y z : ℝ} (hlo : deg 26 ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hhi : z ≤ deg 116) (hs : x+y+z=π) :
    (g x + g y + g z)/7 < 1.72 := by
  let X := blend x (deg 26)
  let Y := blend y (deg 38)
  let Z := blend z (deg 116)
  have hconst (q t : ℝ) : blend q q t = q := by unfold blend; ring
  have hh : deg 26 ≤ deg 38 ∧ deg 38 ≤ deg 116 ∧ deg 116 < π := by
    unfold deg; constructor <;> [skip;constructor] <;> linarith [pi_pos]
  have data (t : ℝ) (ht : t ∈ Icc 0 1) :
      deg 26 ≤ X t ∧ X t ≤ Y t ∧ Y t ≤ Z t ∧ Z t ≤ deg 116 ∧ X t+Y t+Z t = π := by
    refine ⟨?_,blend_le hxy hh.1 ht,blend_le hyz hh.2.1 ht,?_,?_⟩
    · simpa only [hconst] using blend_le hlo (le_refl (deg 26)) ht
    · simpa only [hconst] using blend_le hhi (le_refl (deg 116)) ht
    · dsimp [X,Y,Z,blend,deg]; linear_combination (1-t)*hs
  let G := fun t => g (X t)+g (Y t)+g (Z t)
  let D := fun t => gSlope (X t)*(deg 26-x) + gSlope (Y t)*(deg 38-y) + gSlope (Z t)*(deg 116-z)
  have hp : 0 < deg 26 := by unfold deg; positivity
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt G (D t) t := by
    obtain ⟨hl,h₁,h₂,hu,_⟩ := data t ht
    have dx := (g_deriv (x := X t) ⟨hp.trans_le hl,(h₁.trans (h₂.trans hu)).trans_lt hh.2.2⟩).comp t
      (blend_deriv x (deg 26) t)
    have dy := (g_deriv (x := Y t) ⟨hp.trans_le (hl.trans h₁),(h₂.trans hu).trans_lt hh.2.2⟩).comp t
      (blend_deriv y (deg 38) t)
    have dz := (g_deriv (x := Z t) ⟨hp.trans_le ((hl.trans h₁).trans h₂),hu.trans_lt hh.2.2⟩).comp t
      (blend_deriv z (deg 116) t)
    exact (dx.add dy).add dz
  have hm : MonotoneOn G (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    obtain ⟨hl,h₁,h₂,_,he⟩ := data t (interior_subset ht)
    have hA := slope_order (hp.trans_le hl) h₁ ((hl.trans h₁).trans h₂) he
    have hB := slope_order (hp.trans_le (hl.trans h₁)) h₂ hl (by linarith only [he])
    have hb : deg 38-y = (x-deg 26) - (deg 116-z) := by unfold deg; linarith only [hs]
    change 0 ≤ D t
    dsimp only [D]; rw [hb]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hlo),
      mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hhi)]
  have hend := hm (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  simp only [G,X,Y,Z,blend,sub_zero,sub_self,zero_mul,one_mul,zero_add,add_zero] at hend
  linarith only [hend,fixed_K]

private theorem trig_cosine_rule {x y z : ℝ} (h : x+y+z=π) :
    2 * sin y * sin z * cos x = sin y^2 + sin z^2 - sin x^2 := by
  rw [show x=π-(y+z) by linarith, sin_pi_sub, cos_pi_sub, sin_add,cos_add]
  linear_combination sin y ^ 2 * sin_sq_add_cos_sq z + sin z ^ 2 * sin_sq_add_cos_sq y

theorem K_identity {x y z : ℝ} (hx : 0 < sin x) (hy : 0 < sin y) (hz : 0 < sin z)
    (hs : x+y+z=π) :
    (sin x^2+sin y^2+sin z^2-(sin x+sin y+sin z)^2/7) /
      (2*sin x*sin y*sin z) = (g x+g y+g z)/7 := by
  unfold g
  field_simp [hx.ne',hy.ne',hz.ne']
  nlinarith only [trig_cosine_rule hs, trig_cosine_rule (x := y) (y := z) (z := x) (by linarith),
    trig_cosine_rule (x := z) (y := x) (z := y) (by linarith)]

end Disk7.Variance
