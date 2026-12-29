module

public import Cyc22PaleyBandEightFifthUpper

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial IntegralJet

variable {p : BandSeven.Parity.Panel} {h n : Three} {u : IntegralDual p.points}
  {b : F[X]} {v : ↥h.sites → F[X]}

/-- Quadratic combination of the total and the second polynomial coefficient. -/
@[expose] def h2 (p : BandSeven.Parity.Panel) := p.total^2 - qa p
/-- Cubic combination of the total and the next two polynomial coefficients. -/
@[expose] def h3 (p : BandSeven.Parity.Panel) :=
  p.total^3 - 2*p.total*qa p - qb p

theorem top_slots (p : BandSeven.Parity.Panel) (u : IntegralDual p.points) :
    slot u 3 5 = h2 p ∧ slot u 3 6 = h3 p ∧
      (p.total = 0 → slot u 3 7 = (qa p)^2 - qc p) := by
  have lo (n : ℕ) (hn : n < 4) :
      slot u 3 n = if (3:ℕ) = n then 1 else 0 :=
    slot_low (by rw [p.card]; decide) (by rw [p.card]; exact hn)
  have he := (SevenSix.four_slots p u).1
  have h₅ : slot u 3 5 = h2 p := by
    rw [show 5 = 1+4 from rfl,reduction]
    simp +decide [lo,he,h2,pow_two]
  refine ⟨h₅,?_,?_⟩
  · rw [show 6 = 2+4 from rfl,reduction]
    simp +decide [lo,he,h₅,h2,h3]
    ring
  · intro h
    rw [show 7 = 3+4 from rfl,reduction]
    simp +decide [lo,he,h₅,h2,h]
    ring

theorem top_factors (p : BandSeven.Parity.Panel) (u : IntegralDual p.points) :
    amp u 3 2 = 5*h2 p ∧ amp u 3 3 = -h3 p ∧
      (p.total = 0 → amp u 3 4 = 3*((qa p)^2 - qc p)) := by
  have ht (j : ℕ) (hj : 3+j < 11) :
      amp u 3 j = ((3:ℕ).factorial:F)/(3+j).factorial * slot u 3 (3+j) :=
    amp_eq (by rw [p.card]; decide) hj
  obtain ⟨h₅,h₆,h₇⟩ := top_slots p u
  refine ⟨?_,?_,?_⟩
  · rw [ht 2 (by decide),show 3+2 = 5 from rfl,h₅]
    exact congrArg (· * h2 p) (by apply (div_eq_iff _).mpr <;> decide)
  · rw [ht 3 (by decide),show 3+3 = 6 from rfl,h₆,
      show ((3:ℕ).factorial:F)/(6:ℕ).factorial = -1 by
        apply (div_eq_iff _).mpr <;> decide,neg_one_mul]
  · intro h
    rw [ht 4 (by decide),show 3+4 = 7 from rfl,h₇ h]
    exact congrArg (· * ((qa p)^2 - qc p)) (by apply (div_eq_iff _).mpr <;> decide)

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
