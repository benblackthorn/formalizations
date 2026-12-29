module

public import Cyc22DigitsLabelCentralFlatBucketSum

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Allowed coefficient patterns for the five specified buckets. -/
abbrev BucketPattern (a b d e g : ℕ) : Prop :=
  (a = 0 ∧ b = 1 ∧ d = 0 ∧ e = 0 ∧ g = 1) ∨
  (a = 2 ∧ b = 0 ∧ d = 0 ∧ e = 0 ∧ g = 1) ∨
  (a = 1 ∧ b = 1 ∧ d = 0 ∧ e = 1 ∧ g = 0) ∨
  (a = 1 ∧ b = 2 ∧ d = 1 ∧ e = 0 ∧ g = 0) ∨
  (a = 1 ∧ b = 0 ∧ d = 2 ∧ e = 0 ∧ g = 1) ∨
  (a = 0 ∧ b = 2 ∧ d = 0 ∧ e = 0 ∧ g = 2) ∨
  (a = 0 ∧ b = 1 ∧ d = 2 ∧ e = 1 ∧ g = 0)

/-- The charge is at most 6·4+2·1+3·2=32, so the only
positive multiples are 11 and 22. These are linear integer
cuts on five occupancies, not a search over sign words. -/
theorem bucket_cut {a b d e g : ℕ}
    (ha : a ≤ 2) (hb : b ≤ 2) (hd : d ≤ 2) (he : e ≤ 1) (hg : g ≤ 2)
    (hl : 2 ≤ a+b+d+e+g) (hh : a+b+d+e+g ≤ 4)
    (hm : chargeTotal a b d e g % 11 = 0) : BucketPattern a b d e g := by
  unfold chargeTotal at hm
  have hw : a+2*b+6*d+8*e+9*g = 11 ∨ a+2*b+6*d+8*e+9*g = 22 := by
    have hn : a+2*b+6*d+8*e+9*g ≤ 32 := by omega
    omega
  clear hm
  rcases hw with h|h
  · by_cases h₁ : 0 < g
    · by_cases h₂ : b = 0
      · by_cases h₃ : d = 0 <;> by_cases h₄ : e = 0 <;> exact .inr (.inl (by omega))
      · exact .inl (by omega)
    by_cases h₂ : 0 < e
    · exact .inr (.inr (.inl (by omega)))
    exact .inr (.inr (.inr (.inl (by omega))))
  · refine .inr (.inr (.inr (.inr ?_)))
    by_cases h₁ : g = 2
    · by_cases h₃ : d = 0 <;> exact .inr (.inl (by omega))
    by_cases h₂ : g = 1
    · by_cases h₃ : e = 1
      · by_cases h₄ : d = 0 <;> omega
      exact .inl (by omega)
    exact .inr (.inr (by omega))

theorem Collision.buckets {C : Keys} {s t : F} (h : Collision C s t) :
    ∃ A B D E G, Blocks A B D E G ∧ C = bands A B D E G ∧
      BucketPattern A.card B.card D.card E.card G.card := by
  obtain ⟨A,B,D,E,G,hb,hc⟩ := carve h.band
  refine ⟨A,B,D,E,G,hb,hc,?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hb.bounds
  refine bucket_cut h₁ h₂ h₃ h₄ h₅ ?_ ?_ (hb.multiple (hc ▸ h.base))
  · rw [← hb.size,← hc]
    exact h.band.lower
  · rw [← hb.size,← hc]
    exact h.band.upper

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
