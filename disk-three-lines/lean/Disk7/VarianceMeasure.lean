import Disk7.VarianceAlgebra
import Disk7.VarianceGeometry
import Disk7.VarianceSlice

/-! Barycentric sign moments of disk area. Centering the two opposite wedges gives the pair bound. -/

noncomputable section
open Set Real MeasureTheory Filter
open scoped InnerProductSpace

namespace Disk7.Variance

def pieceAreas (b : Basis) (s : Mask) : ℝ := volume.real (signRegion b s)

theorem empty_region (b : Basis) : signRegion b ∅ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨_,hp⟩
  have h : (∑ i, b.coord i p) ≤ 0 := Finset.sum_nonpos fun i _ => le_of_lt (by simpa using hp i)
  rw [b.sum_coord_apply_eq_one] at h; norm_num at h

private theorem region_measurable (b : Basis) (s : Mask) : MeasurableSet (signRegion b s) := by
  change MeasurableSet (unitDisk ∩ {p : Plane | ∀ i, if i ∈ s then 0 < b.coord i p else b.coord i p < 0})
  apply Metric.isClosed_closedBall.measurableSet.inter
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ s
  · simp only [hi, if_true]
    exact (isOpen_lt continuous_const (b.coord i).continuous_of_finiteDimensional).measurableSet
  · simp only [hi, if_false]
    exact (isOpen_lt (b.coord i).continuous_of_finiteDimensional continuous_const).measurableSet

private theorem region_finite (b : Basis) (s : Mask) : volume (signRegion b s) ≠ ⊤ := by
  exact ((measure_mono (show signRegion b s ⊆ unitDisk from fun _ hp => hp.1)).trans_lt
    (isCompact_closedBall (0 : Plane) 1).measure_lt_top).ne

private theorem union_area (b : Basis) (S : Finset Mask) :
    volume.real (⋃ s ∈ S, signRegion b s) = ∑ s ∈ S, pieceAreas b s := by
  apply measureReal_biUnion_finset _ (fun s _ => region_measurable b s) (fun s _ => region_finite b s)
  intro s _ t _ hst
  apply Set.disjoint_left.mpr
  rintro p ⟨_,hs⟩ ⟨_,ht⟩
  apply hst
  ext i
  have h₁ := hs i
  have h₂ := ht i
  by_cases h : i ∈ s <;> by_cases h' : i ∈ t <;> simp [h,h'] at h₁ h₂ ⊢ <;> linarith

private theorem exists_region (b : Basis) {p : Plane} (hp : p ∈ unitDisk)
    (hne : ∀ i, b.coord i p ≠ 0) : ∃ s ∈ sevenSigns, p ∈ signRegion b s := by
  let s := Finset.univ.filter (fun i => 0 < b.coord i p)
  have hs : p ∈ signRegion b s := by
    refine ⟨hp,fun i => ?_⟩
    by_cases hi : 0 < b.coord i p
    · simp [s,hi]
    · simp [s,hi,lt_of_le_of_ne (le_of_not_gt hi) (hne i)]
  exact ⟨s, Finset.mem_erase.mpr ⟨fun e => by simp [e, empty_region] at hs, Finset.mem_univ _⟩, hs⟩

theorem total_area (b : Basis) : total (pieceAreas b) = π := by
  rw [total, ← union_area]
  have he : (⋃ s ∈ sevenSigns, signRegion b s) =ᵐ[volume] unitDisk := by
    filter_upwards [triangle_coords_ae_nonzero b] with p hp
    apply propext
    change p ∈ (⋃ s ∈ sevenSigns, signRegion b s) ↔ p ∈ unitDisk
    simp only [mem_iUnion]
    refine ⟨fun ⟨_,_,hm⟩ => hm.1, fun hd => ?_⟩
    obtain ⟨s,hs,hm⟩ := exists_region b hd hp
    exact ⟨s,hs,hm⟩
  rw [measureReal_congr he, measureReal_def, unitDisk, Complex.volume_closedBall]
  simp

theorem central_area (b : Basis) (hb : ∀ i, ‖b i‖ < 1) :
    central (pieceAreas b) = area b := by
  rw [central, pieceAreas, measureReal_def, volume_signRegion_univ, volume_trianglePiece
    (hb 0) (hb 1) (hb 2)]
  exact ENNReal.toReal_ofReal (area_pos b).le

theorem single_slice (b : Basis) (hb : ∀ i, ‖b i‖ < 1) (i : Fin 3) :
    single (pieceAreas b) i = sliceF (offset b i) := by
  obtain ⟨n,hn⟩ := side_normal b i
  let S := sevenSigns.filter (fun s => i ∈ s)
  have hsum : (∑ s ∈ S, pieceAreas b s) = central (pieceAreas b) + corner (pieceAreas b) i +
      exterior (pieceAreas b) (i+1) + exterior (pieceAreas b) (i+2) := by
    have hm : ∀ j : Fin 3, sevenSigns.filter (fun s => j ∈ s) =
        {Finset.univ, {j}, {j+1}ᶜ, {j+2}ᶜ} := by decide
    dsimp only [S]; rw [hm]
    fin_cases i <;> simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
      central, corner, exterior] <;> ring
  have he : (⋃ s ∈ S, signRegion b s) =ᵐ[volume]
      {p | p ∈ unitDisk ∧ (coordinates n p).1 ≤ offset b i} := by
    filter_upwards [triangle_coords_ae_nonzero b] with p hp
    apply propext
    change p ∈ (⋃ s ∈ S, signRegion b s) ↔ p ∈ unitDisk ∧ (coordinates n p).1 ≤ offset b i
    simp only [mem_iUnion, hn, S, Finset.mem_filter]
    constructor
    · rintro ⟨s,⟨_,hi⟩,hd,hs⟩
      have hpos : 0 < b.coord i p := by simpa [hi] using hs i
      exact ⟨hd,by linarith only [mul_pos (altitude_pos b i) hpos]⟩
    · rintro ⟨hd,hle⟩
      obtain ⟨s,hs,hm⟩ := exists_region b hd hp
      refine ⟨s,⟨hs,?_⟩,hm⟩
      by_contra hi
      have hneg : b.coord i p < 0 := by simpa [hi] using hm.2 i
      linarith only [hle, mul_neg_of_pos_of_neg (altitude_pos b i) hneg]
  have hh := (offset_abs_le b i).trans_lt (hb (i+1))
  rw [single, ← hsum, ← union_area, measureReal_congr he, disk_side_area n
    (Ioo_subset_Icc_self (abs_lt.mp hh)), total_area]; ring

/-- Reflecting the two positive coordinates gives the opposite wedge at the negated vertex. -/
private theorem inside_wedge (b : Basis) (i : Fin 3) {p : Plane}
    (hj : 0 ≤ b.coord (i+1) p) (hk : 0 ≤ b.coord (i+2) p) :
    -p ∈ orientedWedge (axisDirection (vertex_noncollinear b i)) (-(b i))
      (halfAngle (b i) (b (i+1)) (b (i+2))) := by
  let v := b i
  let n := axisDirection (vertex_noncollinear b i)
  let t := halfAngle (b i) (b (i+1)) (b (i+2))
  have hc : v + (v-p) ∈ oppositeCone (b i) (b (i+1)) (b (i+2)) := by
    refine ⟨_,_,hj,hk,?_⟩
    have he := congrArg Neg.neg (displacement b i p)
    simp only [neg_sub, neg_add_rev, ← smul_neg] at he
    change v + (v-p) - v = _
    rw [add_sub_cancel_left, he]; abel
  rw [oppositeCone_eq_wedge (vertex_noncollinear b i)] at hc
  let R := (rotation n).symm
  change (R v).re ≤ (R (v+(v-p))).re ∧
    |(R (v+(v-p))).im-(R v).im| ≤ ((R (v+(v-p))).re-(R v).re)*tan t at hc
  change (R (-v)).re ≤ (R (-p)).re ∧
    |(R (-p)).im-(R (-v)).im| ≤ ((R (-p)).re-(R (-v)).re)*tan t
  simp only [map_add, map_sub, map_neg, Complex.add_re, Complex.sub_re, Complex.neg_re,
    Complex.add_im, Complex.sub_im, Complex.neg_im] at hc ⊢
  refine ⟨by linarith only [hc.1], ?_⟩
  convert hc.2 using 2 <;> ring_nf

theorem pair_upper (b : Basis) (hb : ∀ i, ‖b i‖ < 1) (i : Fin 3) :
    pair (pieceAreas b) i ≤ 2 * angleAt b i - π +
      2 * sin (angleAt b i) * projection (b i) (b (i+1)) (b (i+2)) ^ 2 := by
  let hn := vertex_noncollinear b i
  let n := axisDirection hn
  let v := b i
  let t := halfAngle v (b (i+1)) (b (i+2))
  let X := projection v (b (i+1)) (b (i+2))
  have ht := halfAngle_mem hn
  have hx := projection_mem hn (hb i)
  have hW {x : ℝ} (h : x ∈ Ioo (-1:ℝ) 1) : 0 ≤ W x t := by
    rw [← W_one ht]; apply (W_strictAntiOn ht).antitoneOn (Ioo_subset_Icc_self h) ⟨by norm_num,le_rfl⟩ h.2.le
  have bound_real {s : Set Plane} {x : ℝ} (h : volume s ≤ ENNReal.ofReal (W x t)) (hx' : 0 ≤ W x t) :
      volume.real s ≤ W x t := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hx'] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hC : corner (pieceAreas b) i ≤ W X t := by
    apply bound_real _ (hW hx)
    rw [volume_signRegion_singleton]; exact corner_volume_le_W hn (hb i)
  let S : Finset Mask := {Finset.univ, {i}ᶜ}
  have hu : (⋃ s ∈ S, signRegion b s) ⊆ Neg.neg ⁻¹' (orientedWedge n (-v) t ∩ unitDisk) := by
    intro p hp
    simp only [mem_iUnion, S, Finset.mem_insert, Finset.mem_singleton] at hp
    obtain ⟨s,hm,hd,hs⟩ := hp
    refine ⟨inside_wedge b i ?_ ?_, by simpa [unitDisk] using hd⟩
    all_goals rcases hm with rfl | rfl
    all_goals first
      | exact le_of_lt (by simpa [show i+1 ≠ i by omega] using hs (i+1))
      | exact le_of_lt (by simpa [show i+2 ≠ i by omega] using hs (i+2))
  have hplus : central (pieceAreas b) + exterior (pieceAreas b) i ≤ W (-X) t := by
    have hs : central (pieceAreas b) + exterior (pieceAreas b) i = ∑ s ∈ S, pieceAreas b s := by
      fin_cases i <;> simp (disch := decide) only [S, Finset.sum_insert, Finset.sum_singleton, central, exterior]
    rw [hs, ← union_area]
    apply bound_real _ (hW ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    apply (measure_mono hu).trans
    rw [Measure.measure_preimage_neg]
    change _ ≤ ENNReal.ofReal (W (-⟪v,(n : Plane)⟫_ℝ) t)
    simpa only [inner_neg_left] using oriented_slice_le_W n (v := -v) (by simpa [v] using hb i) ht
  have he : W X t + W (-X) t = 2*t + sin (2*t)*X^2 := by
    have hneg : -X ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hpos : X ∈ Ioo (-1:ℝ) 1 := hx
    rw [W,W,sin_beta hpos,sin_beta hneg]
    simp only [beta, neg_mul, arcsin_neg, L, H, neg_sq, sin_two_mul]; ring
  have ha : angleAt b i = 2*t := by dsimp [t,v,angleAt,halfAngle]; ring
  rw [pair, total_area, ha]
  change 2 * (central (pieceAreas b) + exterior (pieceAreas b) i + corner (pieceAreas b) i) - π ≤
    2*(2*t)-π+2*sin (2*t)*X^2
  linarith only [hplus,hC,he]

end Disk7.Variance
