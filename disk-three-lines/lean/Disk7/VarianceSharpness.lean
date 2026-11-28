import Disk7.VarianceMeasure
import Disk7.Attain

/-! Sharpness of the variance bound by translating one of three equally spaced diameters. -/

noncomputable section
open Set Real MeasureTheory Filter EuclideanGeometry
open scoped Topology EuclideanGeometry InnerProductSpace

namespace Disk7.Variance

/-- A polynomial majorant for the perturbed six-sector cut. -/
private def majorant (r : ℝ) :=
  (π^2 + 3*(4*r)^2 + 3*(π/3+4*r^2)^2 + (6*r^2+12*r)^2)/8

private theorem equilateral_upper (b : Basis) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hb : ∀ i, ‖b i‖ ≤ r) (ha : ∀ i, angleAt b i = π/3) :
    (∑ s ∈ sevenSigns, pieceAreas b s ^ 2) ≤ majorant r := by
  let A := pieceAreas b
  have hi (i) := (hb i).trans_lt hr'
  have hm (i) : |single A i| ≤ 4*r := by
    change |single (pieceAreas b) i| ≤ _
    rw [single_slice b hi, sliceF_factor, abs_mul, abs_of_nonneg (ratio_bounds _).1, mul_comm (4:ℝ)]
    exact mul_le_mul ((offset_abs_le b i).trans (hb _)) (ratio_bounds _).2 (ratio_bounds _).1 hr.le
  have hu (i) : pair A i ≤ -(π/3) + 2*r^2 := by
    have h := pair_upper b hi i
    rw [ha] at h
    have hx := abs_real_inner_le_norm (b i) (bisector (b i) (b (i+1)) (b (i+2)))
    rw [norm_bisector (vertex_noncollinear b i),mul_one] at hx
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hx.trans (hb i)) 2
    rw [sq_abs] at hsq
    change projection (b i) (b (i+1)) (b (i+2))^2 ≤ r^2 at hsq
    nlinarith only [h,hsq,mul_le_mul_of_nonneg_right (sin_le_one (π/3))
      (sq_nonneg (projection (b i) (b (i+1)) (b (i+2))))]
  obtain ⟨hs,ht⟩ := moment_identities A
  change (∑ i, pair A i) = 4*central (pieceAreas b) - total (pieceAreas b) at hs
  rw [central_area b hi,total_area] at hs
  have hT := area_pos b
  have hp (i) : |pair A i| ≤ π/3+4*r^2 := by
    have he := (cycle_sum (pair A) i).trans hs
    apply abs_le.mpr
    exact ⟨by linarith only [he,hu (i+1),hu (i+2),hT],
      by linarith only [hu i,pi_pos,sq_nonneg r]⟩
  have ht' : |triple A| ≤ 6*r^2+12*r := by
    change triple A = 4*central (pieceAreas b) - ∑ i, single A i at ht
    rw [central_area b hi,Fin.sum_univ_three] at ht
    rw [Fin.sum_univ_three] at hs
    obtain ⟨m₀,m₀'⟩ := abs_le.mp (hm 0)
    obtain ⟨m₁,m₁'⟩ := abs_le.mp (hm 1)
    obtain ⟨m₂,m₂'⟩ := abs_le.mp (hm 2)
    apply abs_le.mpr
    constructor <;> linarith only [ht,hs,hT,hu 0,hu 1,hu 2,m₀,m₀',m₁,m₁',m₂,m₂',sq_nonneg r]
  have sq_bound {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [parseval,total_area]
  change (π^2+F A)/8 ≤ _
  simp only [F,majorant,Fin.sum_univ_three]
  linarith only [sq_bound (hm 0),sq_bound (hm 1),sq_bound (hm 2),
    sq_bound (hp 0),sq_bound (hp 1),sq_bound (hp 2),sq_bound ht']

/-- Two sides pass through zero at 60 degrees. The opposite side is parallel to
its limiting diameter as r decreases. -/
private theorem shifted_cut {r : ℝ} (hr : 0 < r) :
    ∃ (v w z : Plane) (hn : Noncollinear v w z),
      (∀ i, ‖triangleBasis hn i‖ ≤ r) ∧ (∀ i, angleAt (triangleBasis hn) i = π/3) := by
  let w : Plane := (r : ℂ)
  let z : Plane := ⟨r/2,√3*r/2⟩
  have hw : ‖w‖ = r := by simp [w,Complex.norm_real,abs_of_pos hr]
  have hz : ‖z‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change r/2*(r/2)+(√3*r/2)*(√3*r/2) = r^2
    linear_combination (r^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₁ : dist 0 w = r := by simpa using hw
  have h₂ : dist w z = r := by
    apply (sq_eq_sq₀ dist_nonneg hr.le).mp
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
    change (r-r/2)*(r-r/2)+(0-√3*r/2)*(0-√3*r/2)=r^2
    linear_combination (r^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₃ : dist z 0 = r := by simpa using hz
  have hn : Noncollinear 0 w z := by
    have hw' := equilateral_halfAngle hr ((dist_comm w 0).trans h₁)
      ((dist_comm 0 z).trans h₃) ((dist_comm z w).trans h₂)
    unfold halfAngle at hw'
    intro h
    rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mp h with h | h | h | h
    · exact dist_pos.mp (h₁.symm ▸ hr) h
    · exact dist_pos.mp (((dist_comm z w).trans h₂).symm ▸ hr) h
    · linarith only [h,hw',pi_pos]
    · linarith only [h,hw',pi_pos]
  refine ⟨0,w,z,hn,?_,?_⟩
  · intro i
    fin_cases i
    · change ‖(0:Plane)‖ ≤ r; simpa using hr.le
    · exact hw.le
    · exact hz.le
  · intro i
    have ha : halfAngle ((triangleBasis hn) i) ((triangleBasis hn) (i+1)) ((triangleBasis hn) (i+2)) = π/6 := by
      fin_cases i
      · exact equilateral_halfAngle hr h₁ h₂ h₃
      · exact equilateral_halfAngle hr h₂ h₃ h₁
      · exact equilateral_halfAngle hr h₃ h₁ h₂
    change angleAt (triangleBasis hn) i / 2 = π/6 at ha
    linarith only [ha]

end Disk7.Variance

namespace Disk7
open Variance

theorem seven_region_variance_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ (v w z : Plane) (hn : Noncollinear v w z),
      ‖v‖ < 1 ∧ ‖w‖ < 1 ∧ ‖z‖ < 1 ∧
        (∑ s ∈ sevenSigns, (volume (signRegion (triangleBasis hn) s)).toReal ^ 2) < π^2/6 + ε := by
  have hcont : Continuous majorant := by unfold majorant; fun_prop
  have hval : majorant 0 = π^2/6 := by unfold majorant; ring
  have hclose : ∀ᶠ r in 𝓝 (0:ℝ), majorant r < π^2/6+ε :=
    hcont.continuousAt.eventually_lt continuousAt_const (by rw [hval]; linarith)
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < 1 ∧ majorant r < π^2/6+ε :=
    Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi 0)
      ((Filter.Eventually.and (Iio_mem_nhds (by norm_num : (0:ℝ)<1)) hclose).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r,hr,hr',hbound⟩ := hsmall.exists
  obtain ⟨v,w,z,hn,hv,ha⟩ := shifted_cut hr
  exact ⟨v,w,z,hn,(hv 0).trans_lt hr',(hv 1).trans_lt hr',(hv 2).trans_lt hr',
    (equilateral_upper (triangleBasis hn) hr hr' hv ha).trans_lt hbound⟩

end Disk7
