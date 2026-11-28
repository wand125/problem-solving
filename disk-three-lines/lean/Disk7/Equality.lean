import Disk7.Attain

noncomputable section

open Set Real MeasureTheory
open scoped InnerProductSpace

namespace Disk7

/-- Equality in three-term AM–GM, in the cubed form supplied by Heron's formula. -/
private theorem amgm_equality {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 < a+b+c) (he : (a+b+c)^3 = 27*a*b*c) : a = b ∧ b = c := by
  have hid : (a+b-2*c)^2 * (4*(a+b)+c) + 27*c*(a-b)^2 = 0 := by
    linear_combination 4 * he
  have hpos : 0 < 4*(a+b)+c := by linarith
  have hbal : a+b-2*c = 0 := by
    by_contra h
    have h₁ := mul_pos (sq_pos_of_ne_zero h) hpos
    have h₂ : 0 ≤ 27*c*(a-b)^2 := by positivity
    linarith only [hid, h₁, h₂]
  have hc' : 0 < c := by linarith
  rw [hbal, zero_pow (by decide), zero_mul, zero_add] at hid
  have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hid).resolve_left (by positivity)))
  exact ⟨hab, by linarith⟩

private theorem sides_of_sharp_area {v w z : Plane}
    (hp : semiperimeter v w z = 3 * √3 * d) (hT : triangleArea v w z = Astar) :
    dist v w = 2 * √3 * d ∧ dist w z = 2 * √3 * d ∧ dist z v = 2 * √3 * d := by
  let p := semiperimeter v w z
  let a := p - dist v w
  let b := p - dist w z
  let c := p - dist z v
  have hd := d_mem.1
  have hpos : 0 < p := by dsimp only [p]; rw [hp]; positivity
  have ha : 0 ≤ a := by
    dsimp [a,p,semiperimeter]; linarith [dist_triangle v z w, dist_comm v z, dist_comm z w]
  have hb : 0 ≤ b := by
    dsimp [b,p,semiperimeter]; linarith [dist_triangle w v z, dist_comm v w, dist_comm z v]
  have hc : 0 ≤ c := by
    dsimp [c,p,semiperimeter]; linarith [dist_triangle z w v, dist_comm z w, dist_comm v w]
  have hsum : a+b+c = p := by dsimp [a,b,c,p,semiperimeter]; ring
  have hHeron : triangleArea v w z ^ 2 = p*a*b*c := heron v w z
  have he : (a+b+c)^3 = 27*a*b*c := by
    apply mul_left_cancel₀ hpos.ne'
    rw [hsum]
    calc
      p*p^3 = 27 * triangleArea v w z ^ 2 := by
        change semiperimeter v w z * semiperimeter v w z ^ 3 = _
        rw [hp, hT, Astar]
        ring_nf
        rw [show (√3 : ℝ)^4 = 9 by rw [show (4:ℕ) = 2*2 by decide, pow_mul]; norm_num]
        norm_num
        ring
      _ = _ := by rw [hHeron]; ring
  obtain ⟨hab,hbc⟩ := amgm_equality ha hb hc (hsum.symm ▸ hpos) he
  dsimp only [a,b,c,p] at hab hbc hsum
  constructor <;> [skip; constructor] <;> linarith only [hab, hbc, hsum, hp]

/-- The projections fix the centroid. Barycentric expansion of the origin tests all directions. -/
private theorem centered_of_projections (b : AffineBasis (Fin 3) ℝ Plane)
    (dir : Fin 3 → Plane) {r : ℝ} (hr : 0 < r) {c : Plane}
    (hn : ∀ i, ‖dir i‖ = 1) (hv : ∀ i, r • dir i = b i - c)
    (hx : ∀ i, ⟪b i, dir i⟫_ℝ = r) : c = 0 ∧ ∀ i, ‖b i‖ = r := by
  have hperp (i) : ⟪c, dir i⟫_ℝ = 0 := by
    have h := congrArg (fun q => ⟪q, dir i⟫_ℝ) (hv i)
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
      inner_sub_left, hx] at h
    linarith
  have he (i) : ⟪c, b i⟫_ℝ = ⟪c, c⟫_ℝ := by
    have h := congrArg (fun q => ⟪c, q⟫_ℝ) (hv i)
    simp only [real_inner_smul_right, hperp, mul_zero, inner_sub_right] at h
    linarith
  have hz := congrArg (fun q => ⟪c, q⟫_ℝ) (b.linear_combination_coord_eq_self 0)
  simp only [inner_sum, real_inner_smul_right, he, ← Finset.sum_mul, b.sum_coord_apply_eq_one,
    one_mul, inner_zero_right] at hz
  have hc : c = 0 := inner_self_eq_zero.mp hz
  refine ⟨hc, fun i => ?_⟩
  have h := hv i
  rw [hc, sub_zero] at h
  rw [← h, norm_smul, hn, Real.norm_eq_abs, abs_of_pos hr, mul_one]

/-- An optimal cut has centroid zero and all three circumradii equal to the sharp radius. -/
theorem seven_region_equality {v w z : Plane} (hn : Noncollinear v w z)
    (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (hz : ‖z‖ < 1)
    (hmin : ENNReal.ofReal Astar ≤ sevenSigns.inf (fun s => volume (signRegion (triangleBasis hn) s))) :
    v + w + z = 0 ∧ ‖v‖ = 2*d ∧ ‖w‖ = 2*d ∧ ‖z‖ = 2*d := by
  let b := triangleBasis hn
  let t := halfAngles v w z
  let x := projections v w z
  let u := comparisonRadius x t
  have hnc (i : Fin 3) : Noncollinear (b i) (b (i+1)) (b (i+2)) := by
    fin_cases i
    · exact hn
    · exact hn.cycle
    · exact hn.cycle.cycle
  have hnorm (i : Fin 3) : ‖b i‖ < 1 := by fin_cases i <;> assumption
  have ht (i) : t i = halfAngle (b i) (b (i+1)) (b (i+2)) := by fin_cases i <;> rfl
  have hx (i) : x i = projection (b i) (b (i+1)) (b (i+2)) := by fin_cases i <;> rfl
  have hxmem (i) : x i ∈ Ioo (-1 : ℝ) 1 := hx i ▸ projection_mem (hnc i) (hnorm i)
  have hd := d_mem.1
  have hA : 0 < Astar := by unfold Astar; positivity
  have hregion (s) (hs : s ∈ sevenSigns) : ENNReal.ofReal Astar ≤ volume (signRegion b s) :=
    hmin.trans (Finset.inf_le (f := fun s => volume (signRegion b s)) hs)
  have hTmin : Astar ≤ triangleArea v w z := by
    have h := hregion Finset.univ (by decide)
    rw [volume_signRegion_univ] at h
    change ENNReal.ofReal Astar ≤ volume (trianglePiece v w z) at h
    rw [volume_trianglePiece hv hw hz] at h
    exact (ENNReal.ofReal_le_ofReal_iff'.mp h).resolve_right hA.not_ge
  have hW (i) : Astar ≤ W (x i) (t i) := by
    have h := hregion {i} (by simp [sevenSigns])
    rw [volume_signRegion_singleton] at h
    rw [hx, ht]
    exact (ENNReal.ofReal_le_ofReal_iff'.mp (h.trans (corner_volume_le_W (hnc i) (hnorm i)))).resolve_right
      hA.not_ge
  have htpos (i) : 0 < t i := by rw [ht]; exact (halfAngle_mem (hnc i)).1
  obtain ⟨hu,hG⟩ := jensen_step (x := x) (t := t) hA htpos
    (sum_halfAngles hn) hxmem hW
  have hrad : u = (2 / (3 * √3)) * semiperimeter v w z := by
    rw [semiperimeter_identity hn]; rfl
  have hu0 : 0 ≤ u := by rw [hrad, semiperimeter]; positivity
  have hTmax : triangleArea v w z ≤ equilateralArea u := by
    apply (triangleArea_le v w z).trans_eq
    rw [hrad, equilateralArea]
    field_simp
    ring
  have h2d : 2*d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [d_mem.2]⟩
  have h2d' : 2*d ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, h2d.2⟩
  have harea : equilateralArea (2*d) = Astar := by unfold equilateralArea Astar; ring
  have hu_eq : u = 2*d := by
    apply le_antisymm
    · apply le_of_not_gt
      intro h
      have hlt := G_strictAntiOn h2d' hu h
      rw [G_two_d] at hlt
      exact hG.not_gt hlt
    · apply le_of_not_gt
      intro h
      have hlt := equilateralArea_strictMonoOn ⟨hu0, hu.2⟩ h2d h
      rw [harea] at hlt
      exact (hTmin.trans hTmax).not_gt hlt
  have hp : semiperimeter v w z = 3 * √3 * d := by
    rw [hu_eq] at hrad
    field_simp at hrad
    linarith only [hrad]
  rw [hu_eq, harea] at hTmax
  obtain ⟨h₁,h₂,h₃⟩ := sides_of_sharp_area hp (hTmax.antisymm hTmin)
  have hside (i j : Fin 3) (hij : i ≠ j) : dist (b i) (b j) = 2 * √3 * d := by
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim | exact h₁ | exact h₂ | exact h₃
      | exact (dist_comm ..).trans h₁ | exact (dist_comm ..).trans h₂ | exact (dist_comm ..).trans h₃
  have ht_eq (i) : t i = π / 6 := by
    rw [ht]
    exact equilateral_halfAngle (by positivity) (hside i (i+1) (by omega))
      (hside (i+1) (i+2) (by omega)) (hside (i+2) i (by omega))
  have hxle (i) : x i ≤ 2*d := by
    have h := hW i
    rw [ht_eq, ← G_two_d] at h
    exact le_of_not_gt fun hg => h.not_gt (G_strictAntiOn h2d' (Ioo_subset_Icc_self (hxmem i)) hg)
  have hsum := semiperimeter_identity hn
  change semiperimeter v w z = ∑ i, x i * cos (t i) at hsum
  simp only [ht_eq, cos_pi_div_six, ← Finset.sum_mul, hp] at hsum
  have hxsum : ∑ i, x i = 6*d := by
    apply mul_right_cancel₀ (by positivity : √3 / 2 ≠ 0)
    linarith only [hsum]
  have hx_eq (i) : x i = 2*d := by
    apply (hxle i).lt_or_eq.resolve_left
    intro hi
    have h := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hxle j)
      ⟨i, Finset.mem_univ _, hi⟩
    rw [hxsum, Fin.sum_univ_three] at h
    linarith
  let c : Plane := (1/3 : ℝ) • (v+w+z)
  let dir (i : Fin 3) := bisector (b i) (b (i+1)) (b (i+2))
  have hvec (i) : (2*d) • dir i = b i - c := by
    have h := equilateral_bisector (hnc i) (hside i (i+1) (by omega))
      (hside (i+1) (i+2) (by omega)) (hside (i+2) i (by omega))
    have hcyc : b i + b (i+1) + b (i+2) = v+w+z := by
      fin_cases i
      · rfl
      · change w+z+v = _; abel
      · change z+v+w = _; abel
    exact h.trans (by rw [hcyc])
  obtain ⟨hc,hnorms⟩ := centered_of_projections b dir (by linarith : 0 < 2*d)
    (fun i => norm_bisector (hnc i)) hvec (fun i => (hx i).symm.trans (hx_eq i))
  exact ⟨(smul_eq_zero.mp hc).resolve_left (by norm_num), hnorms 0, hnorms 1, hnorms 2⟩

private theorem vertices_with_first_fixed {w z : Plane} (hs : symV 0 + w + z = 0)
    (hw : ‖w‖ = 2*d) (hz : ‖z‖ = 2*d) :
    (w = symV 1 ∧ z = symV 2) ∨ (w = symV 2 ∧ z = symV 1) := by
  rw [symV_cartesian] at hs ⊢
  have hr := congrArg Complex.re hs
  have hi := congrArg Complex.im hs
  change 0 + w.re + z.re = 0 at hr
  change 2*d + w.im + z.im = 0 at hi
  have hwr := Complex.sq_norm_sub_sq_re w
  have hzr := Complex.sq_norm_sub_sq_re z
  rw [hw] at hwr
  rw [hz, show z.re = -w.re by linarith, show z.im = -2*d - w.im by linarith] at hzr
  have him : w.im = -d := by
    apply mul_left_cancel₀ d_mem.1.ne'
    nlinarith only [hwr, hzr]
  rw [him] at hwr
  have hsq : w.re^2 = (√3*d)^2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  change (w = ⟨-√3*d,-d⟩ ∧ z = ⟨√3*d,-d⟩) ∨ (w = ⟨√3*d,-d⟩ ∧ z = ⟨-√3*d,-d⟩)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · right; constructor <;> apply Complex.ext <;> dsimp <;> linarith
  · left; constructor <;> apply Complex.ext <;> dsimp <;> linarith

/-- As an unordered set, every maximizing triangle is a rotation of the symmetric vertex set. -/
theorem seven_region_equality_set {v w z : Plane} (hn : Noncollinear v w z)
    (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (hz : ‖z‖ < 1)
    (hmin : ENNReal.ofReal Astar ≤ sevenSigns.inf (fun s => volume (signRegion (triangleBasis hn) s))) :
    ∃ u : Circle, ({v,w,z} : Set Plane) = (rotation u) '' range symV := by
  obtain ⟨hs,hrv,hrw,hrz⟩ := seven_region_equality hn hv hw hz hmin
  have hpos : 0 < 2*d := by linarith [d_mem.1]
  have hrad : ‖symV 0‖ = 2*d := by
    rw [symV, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos]
  let u : Circle := ⟨v / symV 0, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, hrv, hrad, div_self hpos.ne'])⟩
  let R := (rotation u).symm
  have hfirst : R v = symV 0 := by
    apply (rotation u).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (div_mul_cancel₀ v (norm_pos_iff.mp (hrad.symm ▸ hpos))).symm
  have hsum : symV 0 + R w + R z = 0 := by rw [← hfirst, ← map_add, ← map_add, hs, map_zero]
  have hrange : range symV = {symV 0, symV 1, symV 2} := by
    ext p
    simp [Fin.exists_fin_succ, eq_comm]
  have hset : ({R v, R w, R z} : Set Plane) = range symV := by
    rw [hfirst, hrange]
    rcases vertices_with_first_fixed hsum ((R.norm_map w).trans hrw) ((R.norm_map z).trans hrz)
      with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, Set.pair_comm]
  refine ⟨u, ?_⟩
  rw [← hset, image_insert_eq, image_insert_eq, image_singleton]
  simp [R]

end Disk7
