import Disk7.VarianceSlice

/-! Rational certificates for the fixed angles and constants in the variance inequality. -/

noncomputable section
open Set Real

namespace Disk7.Variance

def B : ℝ := 73/5
def deg (a : ℝ) := a*π/180
def deficit (x : ℝ) := π-2*x-2*sin x
def vertexBound (x : ℝ) := B*(1-cos x) + (5/2)*deficit x - 25/16
def g (x : ℝ) := (6*cos x-1)/sin x

private theorem compare_from_zero {f : ℝ → ℝ} {f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => (hf y).hasDerivWithinAt)
    (fun y hy => hd y (interior_subset hy))
  simpa only [h0] using hm (show (0:ℝ) ∈ Ici 0 by simp) hx hx

private def S3 (x : ℝ) := x - x^3/6
private def C4 (x : ℝ) := 1 - x^2/2 + x^4/24
private def S5 (x : ℝ) := S3 x + x^5/120
private def C6 (x : ℝ) := C4 x - x^6/720
private def S7 (x : ℝ) := S5 x - x^7/5040
private def C8 (x : ℝ) := C6 x + x^8/40320

private theorem derivS3 (x : ℝ) : HasDerivAt S3 (1-x^2/2) x := by
  apply (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6))).congr_deriv
  dsimp only [id_eq, S3, C4, S5, C6, S7]; ring

private theorem derivC4 (x : ℝ) : HasDerivAt C4 (-S3 x) x := by
  apply (((((hasDerivAt_id x).pow 2).div_const 2).const_sub 1).add (((hasDerivAt_id x).pow 4).div_const 24)).congr_deriv
  dsimp only [id_eq, S3, C4, S5, C6, S7]; ring

private theorem derivS5 (x : ℝ) : HasDerivAt S5 (C4 x) x := by
  apply ((derivS3 x).add (((hasDerivAt_id x).pow 5).div_const 120)).congr_deriv
  dsimp only [id_eq, S3, C4, S5, C6, S7]; ring

private theorem derivC6 (x : ℝ) : HasDerivAt C6 (-S5 x) x := by
  apply ((derivC4 x).sub (((hasDerivAt_id x).pow 6).div_const 720)).congr_deriv
  dsimp only [id_eq, S3, C4, S5, C6, S7]; ring

private theorem derivS7 (x : ℝ) : HasDerivAt S7 (C6 x) x := by
  apply ((derivS5 x).sub (((hasDerivAt_id x).pow 7).div_const 5040)).congr_deriv
  dsimp only [id_eq, S3, C4, S5, C6, S7]; ring

private theorem derivC8 (x : ℝ) : HasDerivAt C8 (-S7 x) x := by
  apply ((derivC6 x).add (((hasDerivAt_id x).pow 8).div_const 40320)).congr_deriv
  dsimp only [id_eq, S3, C4, S5, C6, S7]; ring

private theorem taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    S7 x ≤ sin x ∧ sin x ≤ S5 x ∧ C6 x ≤ cos x ∧ cos x ≤ C8 x := by
  have c4 {u : ℝ} (hu : 0 ≤ u) : cos u ≤ C4 u := sub_nonneg.mp <| compare_from_zero
    (fun y => (derivC4 y).sub (hasDerivAt_cos y)) (by norm_num [C4])
    (fun y hy => by change 0 ≤ -(y-y^3/6) - -sin y; linarith only [sin_ge_sub_cube hy]) hu
  have s5 {u : ℝ} (hu : 0 ≤ u) : sin u ≤ S5 u := sub_nonneg.mp <| compare_from_zero
    (fun y => (derivS5 y).sub (hasDerivAt_sin y)) (by norm_num [S5,S3])
    (fun y hy => sub_nonneg.mpr (c4 hy)) hu
  have c6 {u : ℝ} (hu : 0 ≤ u) : C6 u ≤ cos u := sub_nonneg.mp <| compare_from_zero
    (fun y => (hasDerivAt_cos y).sub (derivC6 y)) (by norm_num [C6,C4])
    (fun y hy => by linarith only [s5 hy]) hu
  have s7 {u : ℝ} (hu : 0 ≤ u) : S7 u ≤ sin u := sub_nonneg.mp <| compare_from_zero
    (fun y => (hasDerivAt_sin y).sub (derivS7 y)) (by norm_num [S7,S5,S3])
    (fun y hy => sub_nonneg.mpr (c6 hy)) hu
  refine ⟨s7 hx, s5 hx, c6 hx, sub_nonneg.mp ?_⟩
  exact compare_from_zero (fun y => (derivC8 y).sub (hasDerivAt_cos y)) (by norm_num [C8,C6,C4])
    (fun y hy => by linarith only [s7 hy]) hx

/-- Interval evaluation of the alternating polynomials, with rational endpoints. -/
private theorem trig_box {x l u sl su cl cu : ℝ}
    (hl : 0 ≤ l) (hxl : l ≤ x) (hxu : x ≤ u)
    (ls : sl ≤ l-u^3/6+l^5/120-u^7/5040) (us : u-l^3/6+u^5/120 ≤ su)
    (lc : cl ≤ 1-u^2/2+l^4/24-u^6/720)
    (uc : 1-l^2/2+u^4/24-l^6/720+u^8/40320 ≤ cu) :
    sl ≤ sin x ∧ sin x ≤ su ∧ cl ≤ cos x ∧ cos x ≤ cu := by
  have lo (n : ℕ) := pow_le_pow_left₀ hl hxl n
  have hi (n : ℕ) := pow_le_pow_left₀ (hl.trans hxl) hxu n
  obtain ⟨h₁,h₂,h₃,h₄⟩ := taylor_bounds (hl.trans hxl)
  dsimp only [S7,S5,S3,C8,C6,C4] at h₁ h₂ h₃ h₄
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [ls, h₁, hxl, hi 3, lo 5, hi 7]
  · linarith only [us, h₂, hxu, lo 3, hi 5]
  · linarith only [lc, h₃, hi 2, lo 4, hi 6]
  · linarith only [uc, h₄, lo 2, hi 4, lo 6, hi 8]

private theorem box13 :
    0.22495 ≤ sin (deg 13) ∧ sin (deg 13) ≤ 0.22496 ∧
    0.97437 ≤ cos (deg 13) ∧ cos (deg 13) ≤ 0.97438 := by
  apply trig_box (l := 0.226892) (u := 0.226893) (by norm_num)
  · unfold deg; linarith only [pi_gt_d20]
  · unfold deg; linarith only [pi_lt_d20]
  all_goals norm_num

private theorem box16 :
    0.27563 ≤ sin (deg 16) ∧ sin (deg 16) ≤ 0.27564 ∧
    0.96126 ≤ cos (deg 16) ∧ cos (deg 16) ≤ 0.96127 := by
  apply trig_box (l := 0.279252) (u := 0.279253) (by norm_num)
  · unfold deg; linarith only [pi_gt_d20]
  · unfold deg; linarith only [pi_lt_d20]
  all_goals norm_num

private theorem box26 :
    0.43837 ≤ sin (deg 26) ∧ sin (deg 26) ≤ 0.43838 ∧
    0.89879 ≤ cos (deg 26) ∧ cos (deg 26) ≤ 0.89880 := by
  apply trig_box (l := 0.453785) (u := 0.453786) (by norm_num)
  · unfold deg; linarith only [pi_gt_d20]
  · unfold deg; linarith only [pi_lt_d20]
  all_goals norm_num

private theorem box32 :
    0.52991 ≤ sin (deg 32) ∧ sin (deg 32) ≤ 0.52993 ∧
    0.84804 ≤ cos (deg 32) ∧ cos (deg 32) ≤ 0.84805 := by
  apply trig_box (l := 0.558505) (u := 0.558506) (by norm_num)
  · unfold deg; linarith only [pi_gt_d20]
  · unfold deg; linarith only [pi_lt_d20]
  all_goals norm_num

private theorem box38 :
    0.61566 ≤ sin (deg 38) ∧ sin (deg 38) ≤ 0.61568 ∧
    0.78800 ≤ cos (deg 38) ∧ cos (deg 38) ≤ 0.78802 := by
  apply trig_box (l := 0.663225) (u := 0.663226) (by norm_num)
  · unfold deg; linarith only [pi_gt_d20]
  · unfold deg; linarith only [pi_lt_d20]
  all_goals norm_num

theorem fixed_offsets :
    π/√3 < sliceF (1/2) ∧ √B < 2*sliceF (1/2) ∧ 3.8 < √B := by
  rw [sliceF_half]
  have hs : (1.732:ℝ) < √3 := by apply (lt_sqrt (by norm_num)).mpr; norm_num
  have hB : √B < 3.822 := by apply (sqrt_lt' (by norm_num)).mpr; norm_num [B]
  refine ⟨(div_lt_iff₀ (by positivity)).mpr ?_, by linarith only [hs,hB,pi_gt_d6], ?_⟩
  · nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      mul_pos (sub_pos.mpr hs) pi_pos, pi_lt_d6]
  · apply (lt_sqrt (by norm_num)).mpr; norm_num [B]

theorem fixed_tan : B*tan (deg 16) < 5 := by
  obtain ⟨_,hs,hc,_⟩ := box16
  rw [tan_eq_sin_div_cos, ← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < cos (deg 16)), B]
  linarith only [hs,hc]

theorem fixed_vertex : π^2/3 < vertexBound (deg 26) ∧
    π^2/3 < vertexBound (deg 32) + deficit (deg 38)^2 ∧ 0 < deficit (deg 38) := by
  have hd : 0.58 < deficit (deg 38) := by
    unfold deficit; linarith only [box38.2.1, show deg 38 = 38*π/180 by rfl, pi_gt_d6]
  have hπ := pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2
  refine ⟨?_,?_,by linarith only [hd]⟩
  · unfold vertexBound deficit B
    linarith only [box26.2.1, box26.2.2.2, show deg 26 = 26*π/180 by rfl, pi_gt_d6,hπ]
  · unfold vertexBound B
    have hd32 : deficit (deg 32) = π-2*(32*π/180)-2*sin (deg 32) := rfl
    linarith only [box32.2.1,box32.2.2.2,hd32,pi_gt_d6,hπ,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.58) hd.le 2]

private theorem trig116 : sin (deg 116) = cos (deg 26) ∧ cos (deg 116) = -sin (deg 26) := by
  rw [show deg 116 = deg 26 + π/2 by unfold deg; ring, sin_add_pi_div_two, cos_add_pi_div_two]
  exact ⟨rfl,rfl⟩

theorem fixed_sines : 2/5 < sin (deg 26) ∧ 2/5 < sin (deg 116) ∧ 1/6 < sin (deg 13) := by
  rw [trig116.1]; exact ⟨by linarith only [box26.1], by linarith only [box26.2.2.1],
    by linarith only [box13.1]⟩

theorem fixed_K : (g (deg 26) + g (deg 38) + g (deg 116))/7 < 1.72 := by
  have h26 : g (deg 26) < 10.0212 := by
    rw [g, div_lt_iff₀ (by linarith only [box26.1])]
    linarith only [box26.2.2.2,box26.1]
  have h38 : g (deg 38) < 6.0558 := by
    rw [g, div_lt_iff₀ (by linarith only [box38.1])]
    linarith only [box38.2.2.2,box38.1]
  have h116 : g (deg 116) < -4.0385 := by
    rw [g,trig116.1,trig116.2,div_lt_iff₀ (by linarith only [box26.2.2.1])]
    linarith only [box26.1,box26.2.2.2]
  linarith only [h26,h38,h116]

theorem fixed_product : (8*π/3)*1.72 < B := by unfold B; linarith only [pi_lt_d6]

end Disk7.Variance
