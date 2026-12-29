module

public import Cyc22IntegralOrdered
public import Cyc22IntegralReconstruct

/-! The original two determinants need not agree: multiply each signal by the other one. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

variable {U V : Keys}

/-- Six complex row multipliers scaled by the opposite dual denominators. -/
@[expose] noncomputable def stock (q : C22ProjectiveRoot) (u : IntegralDual U)
    (v : IntegralDual V) (A B : Signal) : Fin 6 → ℂ :=
  six (v.D * multiplier q U A 1) (v.D * multiplier q U A 2)
    (v.D * multiplier q U A 3) (v.D * multiplier q U A 4)
    (u.D * multiplier q V B 1) (u.D * multiplier q V B 2)

theorem stock_live (q : C22ProjectiveRoot) (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3)
    {A B : Signal} (ha : Within U A) (hb : Within V B)
    (h₀ : ft q A 0 = 0) (h₁ : ft q B 0 = 0) (hn : ¬ (A = 0 ∧ B = 0)) :
    (v.D : ℂ) * multiplier q U A 5 ≠ 0 ∨ ∃ i, stock q u v A B i ≠ 0 := by
  by_cases hz : A = 0
  · obtain ⟨r, hr, e⟩ := multiplier_live q v hb (fun z => hn ⟨hz, z⟩)
    right
    have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h with rfl | rfl | rfl
    · exact False.elim (e ((multiplier_zero q hb).trans h₁))
    · exact ⟨4, mul_ne_zero (D_ne u) e⟩
    · exact ⟨5, mul_ne_zero (D_ne u) e⟩
  obtain ⟨r, hr, e⟩ := multiplier_live q u ha hz
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (e ((multiplier_zero q ha).trans h₀))
  · exact Or.inr ⟨0, mul_ne_zero (D_ne v) e⟩
  · exact Or.inr ⟨1, mul_ne_zero (D_ne v) e⟩
  · exact Or.inr ⟨2, mul_ne_zero (D_ne v) e⟩
  · exact Or.inr ⟨3, mul_ne_zero (D_ne v) e⟩
  · exact Or.inl (mul_ne_zero (D_ne v) e)

private theorem sum_six (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range 6, f n) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Finset.sum_range_succ _ 5, Finset.sum_range_succ _ 4, Finset.sum_range_succ _ 3,
    Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one]

private theorem sum_three (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range 3, f n) = f 0 + f 1 + f 2 := by
  rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one]

theorem stock_pair (q : C22ProjectiveRoot) (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) (Q : Quad) (s : Side)
    {A B : Signal} (ha : Within U A) (hb : Within V B)
    (h₀ : ft q A 0 = 0) (h₁ : ft q B 0 = 0) :
    (∑ i, atInt (capWave q 1 - 1) ((ordered u v Q).body s i) * stock q u v A B i) +
      atInt (capWave q 1 - 1) ((ordered u v Q).high s) * (v.D * multiplier q U A 5) =
    (u.D : ℂ) * v.D * (ft q A (Q.site s) + sign s * ft q B (Q.site s)) := by
  let f := atInt (capWave q 1 - 1)
  let z := Q.site s
  have ea := reconstruct q u ha z
  have eb := reconstruct q v hb z
  rw [hu, sum_six, multiplier_zero q ha, h₀, zero_mul, zero_add] at ea
  rw [hv, sum_three, multiplier_zero q hb, h₁, zero_mul, zero_add] at eb
  rw [six_sum]
  change f (row u 1 z) * (v.D * multiplier q U A 1) +
    (f (row u 2 z) * (v.D * multiplier q U A 2) +
    (f (row u 3 z) * (v.D * multiplier q U A 3) +
    (f (row u 4 z) * (v.D * multiplier q U A 4) +
    (f (C (sign s) * row v 1 z) * (u.D * multiplier q V B 1) +
    f (C (sign s) * row v 2 z) * (u.D * multiplier q V B 2))))) +
    f (row u 5 z) * (v.D * multiplier q U A 5) = _
  simp only [map_mul, show f (C (sign s)) = (sign s : ℂ) from atInt_C _ _]
  dsimp only [f, z] at ea eb ⊢
  linear_combination (v.D : ℂ) * ea + ((sign s : ℂ) * u.D) * eb

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
