import Disk7.VarianceSharpness
import Disk7.VarianceAngles

/-! The strict Brown–Godbole variance inequality for the seven areas of a disk cut. -/

noncomputable section
open Set Real MeasureTheory

namespace Disk7.Variance

private theorem small_coeff {x : ℝ} (hx : x ∈ Icc 0 (deg 32)) :
    B*(1-cos x) ≤ 5*sin x ∧ B*sin x ≤ 5*(1+cos x) := by
  let t := x/2
  have ht : 0 ≤ t := div_nonneg hx.1 (by norm_num)
  have h16 : t ≤ deg 16 := by dsimp [t,deg] at *; linarith [hx.2]
  have h16' : deg 16 < π/2 := by unfold deg; linarith [pi_pos]
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],h16.trans_lt h16'⟩
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
  have hb : 0 ≤ B := by norm_num [B]
  have hm := Real.strictMonoOn_tan.monotoneOn (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],h16.trans_lt h16'⟩)
    (show deg 16 ∈ Ioo (-(π/2)) (π/2) from ⟨by unfold deg; linarith [pi_pos],h16'⟩) h16
  have h := (mul_le_mul_of_nonneg_left hm hb).trans fixed_tan.le
  rw [tan_eq_sin_div_cos,← mul_div_assoc, div_le_iff₀ hc] at h
  rw [show x=2*t by dsimp [t]; ring,sin_two_mul]
  constructor
  · rw [cos_two_mul_eq_one_sub]; nlinarith only [mul_le_mul_of_nonneg_right h hs]
  · rw [cos_two_mul]; nlinarith only [mul_le_mul_of_nonneg_right h hc.le]

private theorem vertex_antitone : AntitoneOn vertexBound (Icc 0 (deg 32)) := by
  have hd (x : ℝ) : HasDerivAt vertexBound (B*sin x-5*(1+cos x)) x := by
    apply (((((hasDerivAt_cos x).const_sub 1).const_mul B).add
      ((((hasDerivAt_id x).const_mul 2).const_sub π |>.sub ((hasDerivAt_sin x).const_mul 2)).const_mul (5/2))).sub_const
      (25/16)).congr_deriv
    ring
  exact antitoneOn_of_deriv_nonpos (convex_Icc ..) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x).deriv]; exact sub_nonpos.mpr (small_coeff (interior_subset hx)).2)

private theorem sorted (f : Fin 3 → ℝ) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ f i ≤ f j ∧ f j ≤ f k := by
  rcases le_total (f 0) (f 1) with h | h <;>
    rcases le_total (f 0) (f 2) with h' | h' <;>
    rcases le_total (f 1) (f 2) with h'' | h'' <;> first
      | exact ⟨0,1,2,by decide,by decide,by decide,h,h''⟩
      | exact ⟨0,2,1,by decide,by decide,by decide,h',h''⟩
      | exact ⟨1,0,2,by decide,by decide,by decide,h,h'⟩
      | exact ⟨1,2,0,by decide,by decide,by decide,h'',h'⟩
      | exact ⟨2,0,1,by decide,by decide,by decide,h',h⟩
      | exact ⟨2,1,0,by decide,by decide,by decide,h'',h⟩

private theorem reordered (f : Fin 3 → ℝ) {i j k : Fin 3} (h₁ : i ≠ j) (h₂ : j ≠ k) (h₃ : k ≠ i) :
    f i+f j+f k = ∑ q, f q := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | rfl | ac_rfl

private theorem components_le (A : Areas) (i j : Fin 3) (hij : i ≠ j) :
    single A (i+1)^2 + single A (i+2)^2 + pair A i^2 + pair A j^2 ≤ F A := by
  have hp : pair A i^2 + pair A j^2 ≤ ∑ k, pair A k^2 := by
    rw [← Finset.sum_pair (f := fun k => pair A k^2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [F, ← cycle_sum (fun k => single A k^2) i]
  linarith only [hp,sq_nonneg (single A i),sq_nonneg (triple A)]

private theorem small_offsets {b : Basis} (hb : ∀ i, ‖b i‖ < 1) (hF : F (pieceAreas b) ≤ π^2/3) (i : Fin 3) :
    √B ≤ ratio (offset b i) := by
  let A := pieceAreas b
  have hsingle : single A i^2 ≤ F A := by
    have h := Finset.single_le_sum (f := fun k => single A k^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    rw [F]; linarith only [h, sq_nonneg (triple A), Finset.sum_nonneg (s := Finset.univ)
      (f := fun k => pair A k^2) (fun k _ => sq_nonneg _)]
  have h3 : 0 < (√3 : ℝ) := by positivity
  have hsq : (π/√3)^2 = π^2/3 := by rw [div_pow,Real.sq_sqrt (by norm_num)]
  have hm : |single A i| ≤ π/√3 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    (by rw [sq_abs,hsq]; exact hsingle.trans hF)
  have hhalf : |offset b i| < 1/2 := by
    by_contra! h
    have hs := sliceF_mono h
    rw [sliceF_abs, ← single_slice b hb] at hs
    exact (fixed_offsets.1.trans_le (hs.trans hm)).false
  have halfRatio := sliceF_factor (1/2)
  rw [← ratio_abs]
  apply le_trans _ (ratio_antitone (show |offset b i| ∈ Ici 0 by exact abs_nonneg (offset b i)) (by norm_num) hhalf.le)
  linarith only [fixed_offsets.2.1,halfRatio]

private theorem vertex_energy {b : Basis} (hb : ∀ i, ‖b i‖ < 1) (hF : F (pieceAreas b) ≤ π^2/3)
    (i : Fin 3) (hs : angleAt b i ≤ deg 32) :
    vertexBound (angleAt b i) ≤ single (pieceAreas b) (i+1)^2 + single (pieceAreas b) (i+2)^2 +
      pair (pieceAreas b) i^2 := by
  let x := angleAt b i
  let X := projection (b i) (b (i+1)) (b (i+2))
  let A := pieceAreas b
  have hm (j : Fin 3) : B * offset b j^2 ≤ single A j^2 := by
    have hB : 0 ≤ B := by norm_num [B]
    have h := pow_le_pow_left₀ (sqrt_nonneg B) (small_offsets hb hF j) 2
    rw [Real.sq_sqrt hB] at h
    rw [show single A j = offset b j*ratio (offset b j) from (single_slice b hb j).trans (sliceF_factor _), mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (offset b j))]
  have hco := (small_coeff ⟨(angle_mem b i).1.le,hs⟩).1
  have hX : X^2 ≤ 1 := by
    have h := projection_mem (vertex_noncollinear b i) (hb i)
    exact (sq_le_one_iff_abs_le_one _).2 (abs_lt.mpr h).le
  have inc := mul_le_mul_of_nonneg_left (incident_offsets b i) (show 0 ≤ B by norm_num [B])
  have hp := pair_upper b hb i
  change pair A i ≤ 2*x-π+2*sin x*X^2 at hp
  change B*((1-cos x)*X^2) ≤ _ at inc
  change B*(1-cos x) ≤ 5*sin x at hco
  change B*(1-cos x)+(5/2)*(π-2*x-2*sin x)-25/16 ≤ _
  nlinarith only [inc,hp,hm (i+1),hm (i+2),sq_nonneg (pair A i+5/4),
    mul_nonneg (sub_nonneg.mpr hco) (sub_nonneg.mpr hX)]

private theorem angles_in_range {b : Basis} (hb : ∀ i, ‖b i‖ < 1) (hF : F (pieceAreas b) ≤ π^2/3) :
    ∀ i, deg 26 < angleAt b i ∧ angleAt b i < deg 116 := by
  let x := angleAt b
  let A := pieceAreas b
  have h26 : (0:ℝ) < deg 26 := by unfold deg; positivity
  have h32 : deg 26 ≤ deg 32 := by unfold deg; linarith [pi_pos]
  have low (i) : deg 26 < x i := by
    by_contra! hi
    have ha := vertex_antitone ⟨(angle_mem b i).1.le,hi.trans h32⟩ ⟨h26.le,h32⟩ hi
    have hc := components_le A i (i+1) (by omega)
    have hv := vertex_energy hb hF i (hi.trans h32)
    linarith only [fixed_vertex.1,ha,hc,hv,hF,sq_nonneg (pair A (i+1))]
  intro k
  refine ⟨low k,?_⟩
  by_contra! hk
  have high_contra (i j : Fin 3) (hij : i ≠ j) (hxy : x i ≤ x j) (hsum : x i+x j+x k=π) : False := by
    have h64 : x i + x j ≤ deg 64 := by unfold deg at hk ⊢; linarith only [hk,hsum]
    have hi : x i ≤ deg 32 := by unfold deg at h64 ⊢; linarith only [hxy,h64]
    have hj : x j ≤ deg 38 := by have h := low i; unfold deg at h h64 ⊢; linarith only [h,h64]
    have hv := (vertex_antitone ⟨(angle_mem b i).1.le,hi⟩ ⟨h26.le.trans h32,le_rfl⟩ hi).trans
      (vertex_energy hb hF i hi)
    have hX := projection_mem (vertex_noncollinear b j) (hb j)
    have hsq := (sq_le_one_iff_abs_le_one _).2 (abs_lt.mpr hX).le
    have hp := pair_upper b hb j
    have hm : sin (x j) ≤ sin (deg 38) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [(angle_mem b j).1,pi_pos] : -(π/2) ≤ x j)
        (by unfold deg; linarith [pi_pos]) hj
    have he : pair A j ≤ -deficit (deg 38) := by
      unfold deficit
      nlinarith only [hp,hj,hm,mul_le_mul_of_nonneg_left hsq (sin_angle_pos b j).le]
    have hpair := pow_le_pow_left₀ fixed_vertex.2.2.le (show deficit (deg 38) ≤ -(pair A j) by linarith) 2
    linarith only [fixed_vertex.2.1, hv,hpair,components_le A i j hij,hF]
  have hsum := (cycle_sum x k).trans (sum_angles b)
  rcases le_total (x (k+1)) (x (k+2)) with h | h
  · exact high_contra (k+1) (k+2) (by omega) h (by linarith only [hsum])
  · exact high_contra (k+2) (k+1) (by omega) h (by linarith only [hsum])

private theorem sine_lower {x : ℝ} (h : deg 26 < x ∧ x < deg 116) : 2/5 < sin x := by
  by_cases hx : x ≤ π/2
  · exact fixed_sines.1.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by unfold deg; linarith [pi_pos]) hx h.1.le)
  · rw [← sin_pi_sub x]
    apply fixed_sines.2.1.trans_le
    rw [← sin_pi_sub (deg 116)]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> first | unfold deg; linarith [pi_pos] | linarith [h.2]

theorem energy_strict (b : Basis) (hb : ∀ i, ‖b i‖ < 1) : π^2/3 < F (pieceAreas b) := by
  by_contra! hF
  let A := pieceAreas b
  let x := angleAt b
  let a := fun i => sin (x i)
  let m := single A
  let h := offset b
  let w := fun i => √B * a i / ratio (h i)
  have hr := angles_in_range hb hF
  have ha (i) : 2/5 < a i := sine_lower (hr i)
  have ha0 (i) : 0 < a i := sin_angle_pos b i
  have hB : 0 < B := by norm_num [B]
  have hratio (i) := small_offsets hb hF i
  have hr0 (i) : 0 < ratio (h i) := (sqrt_pos.mpr hB).trans_le (hratio i)
  have whi (i) : w i ≤ a i := by
    apply (div_le_iff₀ (hr0 i)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hratio i) (ha0 i).le]
  have wlo (i) : (∑ j, a j)/7 ≤ w i := by
    have hs : (∑ j, a j) ≤ a i+2 := by
      rw [← cycle_sum a i]; linarith only [sin_le_one (x (i+1)),sin_le_one (x (i+2))]
    have hlo : (a i+2)/7 ≤ √B*a i/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right fixed_offsets.2.2.le (ha0 i).le,ha i]
    apply (div_le_div_of_nonneg_right hs (by norm_num)).trans (hlo.trans ?_)
    exact div_le_div_of_nonneg_left (mul_nonneg (sqrt_nonneg _) (ha0 i).le) (hr0 i) (ratio_bounds _).2
  have hd : (∑ i, w i*m i) = √B * ∑ i, a i*h i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hm : m i = h i*ratio (h i) := (single_slice b hb i).trans (sliceF_factor _)
    dsimp only [w]; rw [hm]; field_simp [(hr0 i).ne']
  have cs := weighted_cauchy a m w wlo whi
  rw [hd, mul_pow, Real.sq_sqrt hB.le] at cs
  let N := (∑ i, a i^2)-(∑ i, a i)^2/7
  let D := 2*a 0*a 1*a 2
  have hD : 0 < D := by dsimp only [D]; positivity [ha0 0,ha0 1,ha0 2]
  have hT : area b = (∑ i, a i*h i)^2/D := offset_area b
  have hBT : B*area b ≤ Q m*(N/D) := by
    rw [hT, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right cs hD.le
  have hsum := sum_angles b
  rw [Fin.sum_univ_three] at hsum
  have hK : N/D < 1.72 := by
    simp only [N,D,a,Fin.sum_univ_three]
    rw [K_identity (ha0 0) (ha0 1) (ha0 2) hsum]
    obtain ⟨i,j,k,hij,hjk,hki,hxy,hyz⟩ := sorted x
    have hs := (reordered x hij hjk hki).trans (sum_angles b)
    have hmax := angle_sum_bound (hr i).1.le hxy hyz (hr k).2.le hs
    have he := reordered (fun q => g (x q)) hij hjk hki
    rw [Fin.sum_univ_three] at he
    linarith only [hmax,he]
  have hQ : 0 ≤ Q m := by unfold Q; positivity
  have hlow := energy_lower A (total_area b)
  rw [central_area b hb] at hlow
  have hu : Q m ≤ (8*π/3)*area b := by linarith only [hlow,hF]
  nlinarith only [hBT, mul_le_mul_of_nonneg_left hK.le hQ,
    mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 1.72),
    mul_lt_mul_of_pos_right fixed_product (area_pos b)]

end Disk7.Variance

namespace Disk7

theorem seven_region_variance {v w z : Plane} (hn : Noncollinear v w z)
    (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    π^2/6 < ∑ s ∈ sevenSigns, (volume (signRegion (triangleBasis hn) s)).toReal ^ 2 := by
  let b := triangleBasis hn
  have hb (i : Fin 3) : ‖b i‖ < 1 := by fin_cases i <;> assumption
  change π^2/6 < ∑ s ∈ sevenSigns, Variance.pieceAreas b s ^ 2
  rw [Variance.parseval, Variance.total_area]
  linarith only [Variance.energy_strict b hb]

end Disk7
