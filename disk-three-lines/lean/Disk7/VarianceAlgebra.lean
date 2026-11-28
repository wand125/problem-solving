import Disk7.Signs

/-! The signed moments on the eight masks, Parseval’s identity, and the two quadratic estimates. -/

noncomputable section
open Real

namespace Disk7
namespace Variance

abbrev Mask := Finset (Fin 3)
abbrev Areas := Mask → ℝ

/-- Total mass of the seven nonempty masks. -/
def total (A : Areas) := ∑ s ∈ sevenSigns, A s
def central (A : Areas) := A Finset.univ
def corner (A : Areas) (i : Fin 3) := A {i}
def exterior (A : Areas) (i : Fin 3) := A {i}ᶜ

theorem seven_sum (A : Areas) :
    total A = central A + ∑ i, (corner A i + exterior A i) := by
  have masks : sevenSigns = {Finset.univ, {0}, {0}ᶜ, {1}, {1}ᶜ, {2}, {2}ᶜ} := by decide
  simp (disch := decide) only [total, masks, Finset.sum_insert, Finset.sum_singleton,
    central, corner, exterior, Fin.sum_univ_three]
  ring

/-- Twice the positive-sign mass minus the total mass. -/
def single (A : Areas) (i : Fin 3) :=
  2 * (central A + corner A i + exterior A (i+1) + exterior A (i+2)) - total A

/-- Pair moment of the sides incident to vertex i. -/
def pair (A : Areas) (i : Fin 3) :=
  2 * (central A + exterior A i + corner A i) - total A

def triple (A : Areas) := 2 * (central A + ∑ i, corner A i) - total A
def F (A : Areas) := (∑ i, single A i ^ 2) + (∑ i, pair A i ^ 2) + triple A ^ 2
def Q (m : Fin 3 → ℝ) := (∑ i, m i ^ 2) + (∑ i, m i) ^ 2 / 4

/-- On region s, the product of the signs indexed by S is negative exactly
when an odd number of those indices are absent from s. -/
def moment (A : Areas) (S : Mask) :=
  total (fun s => if Even (S \ s).card then A s else -A s)

theorem moment_table (A : Areas) :
    moment A ∅ = total A ∧ (∀ i, moment A {i} = single A i) ∧
    (∀ i, moment A {i}ᶜ = pair A i) ∧ moment A Finset.univ = triple A := by
  refine ⟨?_,fun i => ?_,fun i => ?_,?_⟩
  all_goals try rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl | rfl | rfl
  all_goals simp (disch := decide) only [moment, single, pair, triple, seven_sum,
    Fin.sum_univ_three, central, corner, exterior, if_pos, if_neg,
    show (0+1 : Fin 3) = 1 by decide, show (0+2 : Fin 3) = 2 by decide,
    show (1+1 : Fin 3) = 2 by decide, show (1+2 : Fin 3) = 0 by decide,
    show (2+1 : Fin 3) = 0 by decide, show (2+2 : Fin 3) = 1 by decide]
  all_goals first | rfl | ring

/-- Parseval for the eight masks with zero mass on the empty mask. -/
theorem parseval (A : Areas) :
    (∑ s ∈ sevenSigns, A s ^ 2) = (total A ^ 2 + F A) / 8 := by
  change total (fun s => A s ^ 2) = _
  simp only [F, single, pair, triple, seven_sum, Fin.sum_univ_three, central, corner, exterior]
  simp only [show (0+1 : Fin 3) = 1 by decide, show (0+2 : Fin 3) = 2 by decide,
    show (1+1 : Fin 3) = 2 by decide, show (1+2 : Fin 3) = 0 by decide,
    show (2+1 : Fin 3) = 0 by decide, show (2+2 : Fin 3) = 1 by decide]
  ring

/-- Parseval with all eight Fourier coefficients explicitly indexed by masks. -/
theorem parseval_eight (A : Areas) :
    (∑ S : Mask, moment A S ^ 2) = 8 * ∑ s ∈ sevenSigns, A s ^ 2 := by
  obtain ⟨he,hs,hp,ht⟩ := moment_table A
  have h := Finset.sum_erase_add Finset.univ (fun S => moment A S ^ 2) (Finset.mem_univ ∅)
  change total (fun S => moment A S ^ 2) + moment A ∅ ^ 2 = _ at h
  rw [← h, seven_sum, he, parseval, F]
  simp only [central,corner,exterior,hs,hp,ht,Finset.sum_add_distrib]
  ring

theorem moment_identities (A : Areas) :
    (∑ i, pair A i) = 4 * central A - total A ∧
      triple A = 4 * central A - ∑ i, single A i := by
  simp only [pair, triple, single, seven_sum, Fin.sum_univ_three]
  constructor
  · ring
  · simp only [show (0+1 : Fin 3) = 1 by decide, show (0+2 : Fin 3) = 2 by decide,
    show (1+1 : Fin 3) = 2 by decide, show (1+2 : Fin 3) = 0 by decide,
    show (2+1 : Fin 3) = 0 by decide, show (2+2 : Fin 3) = 1 by decide]
    ring

theorem energy_lower (A : Areas) (h : total A = π) :
    Q (single A) - (8*π/3) * central A ≤ F A - π^2/3 := by
  obtain ⟨hp, ht⟩ := moment_identities A
  rw [h] at hp
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (pair A) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, hp] at cs
  rw [F, Q, ht]
  nlinarith only [cs, sq_nonneg (16 * central A - 3 * ∑ i, single A i)]

/-- Cauchy–Schwarz in four coordinates, including the sum of the three moments. -/
theorem weighted_cauchy (a m w : Fin 3 → ℝ)
    (hlo : ∀ i, (∑ j, a j) / 7 ≤ w i) (hhi : ∀ i, w i ≤ a i) :
    (∑ i, w i * m i)^2 ≤ Q m * ((∑ i, a i^2) - (∑ i, a i)^2 / 7) := by
  let c := (∑ i, a i)/7
  let M := ∑ i, m i
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (Fin.cons (M/2) m) (Fin.cons (2*c) (fun i => w i - c))
  simp only [Fin.sum_univ_succ (n := 3)] at cs
  simp only [Fin.cons_zero, Fin.cons_succ] at cs
  have hdot : M/2 * (2*c) + ∑ i, m i * (w i-c) = ∑ i, w i*m i := by
    dsimp [M]; rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
  rw [hdot] at cs
  have hb : (∑ i, (w i-c)^2) ≤ ∑ i, (a i-c)^2 := Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (sub_nonneg.mpr (hlo i)) (sub_le_sub_right (hhi i) c) 2
  have hq : 0 ≤ (M/2)^2 + ∑ i, m i^2 := by positivity
  refine cs.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hb ((2*c)^2)) hq).trans_eq ?_)
  simp only [Q, c, M, Fin.sum_univ_three]
  ring

end Variance
end Disk7
