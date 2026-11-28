import Disk7.Jensen
import Disk7.OneVar
import Disk7.Pieces

noncomputable section

open Set Real MeasureTheory

namespace Disk7

/-- The four pieces that suffice for the upper bound, in ordinary Lebesgue area. -/
theorem disk_three_lines {v w z : Plane} (hn : Noncollinear v w z)
    (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    min (volume (trianglePiece v w z))
      (min (volume (cornerPiece v w z)) (min (volume (cornerPiece w z v)) (volume (cornerPiece z v w))))
      ≤ ENNReal.ofReal Astar := by
  let t := halfAngles v w z
  let x := projections v w z
  let B := fun i => W (x i) (t i)
  let a := min (B 0) (min (B 1) (B 2))
  have ht : ∀ i, t i ∈ angles := by
    intro i
    fin_cases i
    · exact halfAngle_mem hn
    · exact halfAngle_mem hn.cycle
    · exact halfAngle_mem hn.cycle.cycle
  have hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1 := by
    intro i
    fin_cases i
    · exact projection_mem hn hv
    · exact projection_mem hn.cycle hw
    · exact projection_mem hn.cycle.cycle hz
  have hpos (i) : 0 < B i := by
    rw [← W_one (ht i)]
    exact W_strictAntiOn (ht i) (Ioo_subset_Icc_self (hx i)) ⟨by norm_num, le_rfl⟩ (hx i).2
  have ha : 0 < a := lt_min (hpos 0) (lt_min (hpos 1) (hpos 2))
  have hle : ∀ i, a ≤ B i := by
    intro i
    fin_cases i
    · exact min_le_left ..
    · exact (min_le_right ..).trans (min_le_left ..)
    · exact (min_le_right ..).trans (min_le_right ..)
  obtain ⟨hu,hG⟩ := jensen_step ha (fun i => (ht i).1) (sum_halfAngles hn) hx hle
  let u := comparisonRadius x t
  have hrad : u = (2 / (3 * √3)) * semiperimeter v w z := by
    rw [semiperimeter_identity hn]; rfl
  have hnon : 0 ≤ u := by rw [hrad, semiperimeter]; positivity
  have hT : triangleArea v w z ≤ equilateralArea u := by
    apply (triangleArea_le v w z).trans_eq
    rw [hrad, equilateralArea]
    field_simp
    ring
  have hC : min (volume (cornerPiece v w z))
      (min (volume (cornerPiece w z v)) (volume (cornerPiece z v w))) ≤ ENNReal.ofReal a := by
    simp only [a, ENNReal.ofReal_min]
    exact min_le_min (corner_volume_le_W hn hv)
      (min_le_min (corner_volume_le_W hn.cycle hw) (corner_volume_le_W hn.cycle.cycle hz))
  rw [volume_trianglePiece hv hw hz]
  calc
    _ ≤ min (ENNReal.ofReal (equilateralArea u)) (ENNReal.ofReal (G u)) :=
      min_le_min (ENNReal.ofReal_le_ofReal hT) (hC.trans (ENNReal.ofReal_le_ofReal hG))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_min]
      exact ENNReal.ofReal_le_ofReal (one_variable_max ⟨hnon, hu.2⟩)

/-- The same bound directly for product Lebesgue measure on pairs of real coordinates. -/
theorem disk_three_lines_cartesian {v w z : ℝ × ℝ} (hn : ¬ Collinear ℝ ({v,w,z} : Set (ℝ × ℝ)))
    (hv : v.1 ^ 2 + v.2 ^ 2 < 1) (hw : w.1 ^ 2 + w.2 ^ 2 < 1) (hz : z.1 ^ 2 + z.2 ^ 2 < 1) :
    min (volume (convexHull ℝ {v,w,z} ∩ cartDisk))
      (min (volume (oppositeCone v w z ∩ cartDisk))
        (min (volume (oppositeCone w z v ∩ cartDisk)) (volume (oppositeCone z v w ∩ cartDisk))))
      ≤ ENNReal.ofReal Astar := by
  let e := Complex.equivRealProdLm
  obtain ⟨v,rfl⟩ := e.surjective v
  obtain ⟨w,rfl⟩ := e.surjective w
  obtain ⟨z,rfl⟩ := e.surjective z
  have hind : Noncollinear v w z := by
    apply affineIndependent_iff_not_collinear_set.mp
    apply AffineIndependent.of_comp e.toLinearMap.toAffineMap
    have hvec : e.toLinearMap.toAffineMap ∘ (![v,w,z] : Fin 3 → Plane) = ![e v,e w,e z] := by
      funext i; fin_cases i <;> rfl
    rw [hvec]
    exact affineIndependent_iff_not_collinear_set.mpr hn
  have norm_lt (u : Plane) (hu : (e u).1 ^ 2 + (e u).2 ^ 2 < 1) : ‖u‖ < 1 := by
    change u.re ^ 2 + u.im ^ 2 < 1 at hu
    nlinarith [Complex.sq_norm_sub_sq_re u, sq_nonneg (‖u‖-1)]
  have hvol (s : Set (ℝ × ℝ)) : volume s = volume (e ⁻¹' s) :=
    (Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv s).symm
  have hd : e ⁻¹' cartDisk = unitDisk := by
    ext u
    change u.re ^ 2 + u.im ^ 2 ≤ 1 ↔ u ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right]
    have he := Complex.sq_norm_sub_sq_re u
    constructor
    · intro hu; nlinarith [sq_nonneg (‖u‖-1)]
    · intro hu; nlinarith only [he, (sq_le_sq₀ (norm_nonneg u) (by norm_num : (0 : ℝ) ≤ 1)).2 hu]
  have corner (a b c : Plane) :
      volume (oppositeCone (e a) (e b) (e c) ∩ cartDisk) = volume (cornerPiece a b c) := by
    rw [hvol, preimage_inter, hd]
    congr 2
    ext p
    change (∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ e p - e a = r • (e a - e b) + s • (e a - e c)) ↔ _
    simp only [← map_sub, ← map_smul, ← map_add, e.injective.eq_iff]
    rfl
  have hh := e.toLinearMap.toAffineMap.image_convexHull ({v,w,z} : Set Plane)
  change e '' convexHull ℝ {v,w,z} = convexHull ℝ (e '' {v,w,z}) at hh
  simp only [image_insert_eq, image_singleton] at hh
  rw [corner, corner, corner, hvol (_ ∩ cartDisk), preimage_inter, hd, ← hh, preimage_image_eq _ e.injective]
  exact disk_three_lines hind (norm_lt _ hv) (norm_lt _ hw) (norm_lt _ hz)

end Disk7
