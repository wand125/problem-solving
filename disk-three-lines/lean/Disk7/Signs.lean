import Disk7.Main

noncomputable section

open Set MeasureTheory NormedSpace Filter
open scoped Topology

namespace Disk7

/-- The three side lines are the zero sets of the three affine barycentric coordinates. -/
def triangleBasis {v w z : Plane} (hn : Noncollinear v w z) : AffineBasis (Fin 3) ℝ Plane :=
  let hi := affineIndependent_iff_not_collinear_set.mpr hn
  ⟨![v,w,z], hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [Plane, Complex.finrank_real_complex])⟩

/-- The mask records the strictly positive barycentric coordinates on the disk cut along its three side lines. -/
def signRegion (b : AffineBasis (Fin 3) ℝ Plane) (s : Finset (Fin 3)) : Set Plane :=
  {p | p ∈ unitDisk ∧ ∀ i, if i ∈ s then 0 < b.coord i p else b.coord i p < 0}

def sevenSigns : Finset (Finset (Fin 3)) := Finset.univ.erase ∅

theorem card_sevenSigns : sevenSigns.card = 7 := by decide

/-- Each of the seven masks gives a region of positive area when the vertices lie in the open disk. -/
theorem signRegion_volume_pos (b : AffineBasis (Fin 3) ℝ Plane) (hb : ∀ i, ‖b i‖ < 1)
    {s : Finset (Fin 3)} (hs : s ∈ sevenSigns) : 0 < volume (signRegion b s) := by
  classical
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
  let direction := fun j : Fin 3 => if j ∈ s then (1 : ℝ) else -1
  let w := fun (r : ℝ) (j : Fin 3) => r * direction j + if j = i then 1 - r * ∑ k, direction k else 0
  let q := fun r : ℝ => ∑ j, w r j • b j
  have hsum (r : ℝ) : ∑ j, w r j = 1 := by simp [w, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcoord (r : ℝ) (j : Fin 3) : b.coord j (q r) = w r j := by
    change b.coord j (∑ k, w r k • b k) = _
    rw [← Finset.univ.affineCombination_eq_linear_combination b (w r) (hsum r)]
    exact b.coord_apply_combination_of_mem (Finset.mem_univ _) (hsum r)
  have cw (j) : Continuous (fun r => w r j) := by
    unfold w; split <;> fun_prop
  have cq : Continuous q := continuous_finsetSum _ (fun j _ => (cw j).smul continuous_const)
  have hq0 : q 0 = b i := by
    simp only [q, w, zero_mul, sub_zero, zero_add, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hq : ∀ᶠ r in 𝓝 (0 : ℝ), ‖q r‖ < 1 :=
    cq.norm.continuousAt.eventually_lt continuousAt_const (by simpa [hq0] using hb i)
  have hw : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < w r i :=
    continuousAt_const.eventually_lt (cw i).continuousAt (by simp [w])
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ‖q r‖ < 1 ∧ 0 < w r i :=
    Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0)
      ((hq.and hw).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r,hr,hn,hi'⟩ := hp.exists
  have hsign (j : Fin 3) : if j ∈ s then 0 < b.coord j (q r) else b.coord j (q r) < 0 := by
    rw [hcoord]
    by_cases hji : j = i
    · subst j; simpa [hi] using hi'
    · by_cases hj : j ∈ s <;> simp [w, direction, hji, hj, hr]
  have near (j : Fin 3) : ∀ᶠ u in 𝓝 (q r), if j ∈ s then 0 < b.coord j u else b.coord j u < 0 := by
    have hc := (b.coord j).continuous_of_finiteDimensional.continuousAt (x := q r)
    by_cases hj : j ∈ s
    · simpa only [if_pos hj] using continuousAt_const.eventually_lt hc (by simpa [hj] using hsign j)
    · simpa only [if_neg hj] using hc.eventually_lt continuousAt_const (by simpa [hj] using hsign j)
  apply Measure.measure_pos_of_mem_nhds volume (x := q r)
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hn, eventually_all.mpr near]
    with u hu h using ⟨by simpa [unitDisk] using hu.le, h⟩

private theorem univ_region_subset (b : AffineBasis (Fin 3) ℝ Plane) :
    signRegion b Finset.univ ⊆ trianglePiece (b 0) (b 1) (b 2) := by
  rintro p ⟨hp,h⟩
  refine ⟨mem_convexHull_of_exists_fintype (fun i => b.coord i p) b ?_ (b.sum_coord_apply_eq_one p) ?_
    (b.linear_combination_coord_eq_self p), hp⟩
  · intro i
    exact le_of_lt (by simpa using h i)
  · intro i
    fin_cases i <;> simp

private theorem sum_cycle {E : Type*} [AddCommMonoid E] (f : Fin 3 → E) (i : Fin 3) :
    f i + f (i+1) + f (i+2) = ∑ j, f j := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 1 + f 2 + f 0 = _; ac_rfl
  · change f 2 + f 0 + f 1 = _; ac_rfl

/-- Coordinate zero is exactly the full affine line through the opposite pair of vertices. -/
theorem side_line {b : AffineBasis (Fin 3) ℝ Plane} (i : Fin 3) (p : Plane) :
    b.coord i p = 0 ↔ p ∈ line[ℝ, b (i+1), b (i+2)] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · intro h
    have hs := (sum_cycle (fun j => b.coord j p) i).trans (b.sum_coord_apply_eq_one p)
    have hp := (sum_cycle (fun j => b.coord j p • b j) i).trans (b.linear_combination_coord_eq_self p)
    rw [h, zero_smul, zero_add] at hp
    refine ⟨b.coord (i+2) p, ?_⟩
    rw [AffineMap.lineMap_apply_module, show 1 - b.coord (i+2) p = b.coord (i+1) p by linarith]
    exact hp
  · rintro ⟨r,rfl⟩
    rw [AffineMap.apply_lineMap, b.coord_apply_ne (by omega), b.coord_apply_ne (by omega)]
    simp

private theorem mem_cone_of_weights {p v w z : Plane} {a b c : ℝ} (hb : b ≤ 0) (hc : c ≤ 0)
    (hs : a + b + c = 1) (hp : a • v + b • w + c • z = p) : p ∈ oppositeCone v w z := by
  refine ⟨-b, -c, neg_nonneg.mpr hb, neg_nonneg.mpr hc, ?_⟩
  rw [← hp, show a = 1-b-c by linarith]
  simp only [sub_smul, one_smul, smul_sub, neg_smul]
  abel

private theorem singleton_region_subset (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) :
    signRegion b {i} ⊆ cornerPiece (b i) (b (i+1)) (b (i+2)) := by
  rintro p ⟨hp,h⟩
  have hneg (j : Fin 3) (hj : j ≠ i) : b.coord j p ≤ 0 := le_of_lt (by simpa [hj] using h j)
  refine ⟨mem_cone_of_weights (a := b.coord i p) (hneg (i+1) (by omega)) (hneg (i+2) (by omega)) ?_ ?_, hp⟩
  · exact (sum_cycle (fun j => b.coord j p) i).trans (b.sum_coord_apply_eq_one p)
  · exact (sum_cycle (fun j => b.coord j p • b j) i).trans (b.linear_combination_coord_eq_self p)

/-- The minimum over all seven sign patterns of the three side lines. -/
theorem seven_region_bound {v w z : Plane} (hn : Noncollinear v w z)
    (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    sevenSigns.inf (fun s => volume (signRegion (triangleBasis hn) s)) ≤ ENNReal.ofReal Astar := by
  let b := triangleBasis hn
  let m := sevenSigns.inf (fun s => volume (signRegion b s))
  have hT : m ≤ volume (trianglePiece (b 0) (b 1) (b 2)) :=
    (Finset.inf_le (f := fun s => volume (signRegion b s)) (show Finset.univ ∈ sevenSigns by decide)).trans
      (measure_mono (univ_region_subset b))
  have hC (i : Fin 3) : m ≤ volume (cornerPiece (b i) (b (i+1)) (b (i+2))) := by
    apply (Finset.inf_le (f := fun s => volume (signRegion b s)) (show {i} ∈ sevenSigns by simp [sevenSigns])).trans
    exact measure_mono (singleton_region_subset b i)
  exact (le_min hT (le_min (hC 0) (le_min (hC 1) (hC 2)))).trans (disk_three_lines hn hv hw hz)

private theorem ae_coord_ne_zero (b : AffineBasis (Fin 3) ℝ Plane) :
    ∀ᵐ p ∂volume, ∀ i, b.coord i p ≠ 0 := by
  apply eventually_all.mpr
  intro i
  have hproper : line[ℝ, b (i+1), b (i+2)] ≠ ⊤ := by
    intro he
    have h := (side_line i (b i)).2 (by rw [he]; exact AffineSubspace.mem_top ..)
    simp at h
  have hzero : {p : Plane | b.coord i p = 0} = (line[ℝ, b (i+1), b (i+2)] : Set Plane) := by
    ext p
    exact side_line i p
  rw [ae_iff]
  simp only [not_not, hzero]
  exact Measure.addHaar_affineSubspace volume _ hproper

/-- Removing the three side lines preserves the volume of the central triangle. -/
theorem volume_signRegion_univ (b : AffineBasis (Fin 3) ℝ Plane) :
    volume (signRegion b Finset.univ) = volume (trianglePiece (b 0) (b 1) (b 2)) := by
  have hrange : range b = {b 0, b 1, b 2} := by
    ext p
    simp only [mem_range, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
      mem_insert_iff, mem_singleton_iff]
    simp [eq_comm]
  apply measure_congr
  filter_upwards [ae_coord_ne_zero b] with p h
  refine propext ⟨fun hp => univ_region_subset b hp, ?_⟩
  rintro ⟨ht, hd⟩
  rw [← hrange, b.convexHull_eq_nonneg_coord] at ht
  exact ⟨hd, fun i => by simpa using lt_of_le_of_ne (ht i) (h i).symm⟩

/-- The singleton mask and its closed opposite cone differ only on the side lines. -/
theorem volume_signRegion_singleton (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) :
    volume (signRegion b {i}) = volume (cornerPiece (b i) (b (i+1)) (b (i+2))) := by
  apply measure_congr
  filter_upwards [ae_coord_ne_zero b] with p h
  refine propext ⟨fun hp => singleton_region_subset b i hp, ?_⟩
  rintro ⟨⟨r, s, hr, hs, he⟩, hd⟩
  refine ⟨hd, fun j => ?_⟩
  let f := b.coord j
  have diff (x y : Plane) : f.linear (x - y) = f x - f y := f.linearMap_vsub x y
  have hc := congrArg f.linear he
  simp only [diff, map_add, map_smul, smul_eq_mul, f, b.coord_apply] at hc
  by_cases hji : j = i
  · subst j
    simp [show i ≠ i+1 by omega, show i ≠ i+2 by omega] at hc ⊢
    linarith
  · simp only [Finset.mem_singleton, if_neg hji]
    apply lt_of_le_of_ne _ (h j)
    simp only [if_neg hji] at hc
    split_ifs at hc <;> linarith

/-- A disk cut can discard all three side lines simultaneously. -/
theorem triangle_coords_ae_nonzero (b : AffineBasis (Fin 3) ℝ Plane) :
    ∀ᵐ p ∂volume, ∀ i, b.coord i p ≠ 0 := ae_coord_ne_zero b

end Disk7
