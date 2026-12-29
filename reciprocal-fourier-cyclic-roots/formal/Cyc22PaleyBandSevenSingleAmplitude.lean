module

public import Cyc22PaleyBandSevenSingleDual

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

open Polynomial IntegralJet

variable {K H N : Keys} {u : IntegralDual K} {b : F[X]} {v : ↥H → F[X]}

open SixField

/-- Squared first symmetric sum less the second symmetric sum. -/
abbrev second (p : Five) := (p.sym1 id)^2 - p.sym2 id

theorem next_high (p : Five) (u : IntegralDual p.keys) (hc : p.keys.card = 5) :
    slot u 4 6 = second p ∧ (p.sym1 id = 0 → slot u 4 7 = p.sym3 id) := by
  have low (n : ℕ) (hn : n < 5) :
      slot u 4 n = if (4:ℕ) = n then 1 else 0 :=
    slot_low (by rw [hc]; decide) (by rw [hc]; exact hn)
  have hs := (first_high p u hc).1
  constructor
  · rw [show 6 = 1+5 from rfl,slot_steps]
    simp +decide [low,hs,second,pow_two]
  · intro he
    rw [show 7 = 2+5 from rfl,slot_steps]
    simp +decide [low,hs,he]

/-- Prescribed dual amplitudes expressed through the first three symmetric sums. -/
structure Amplitudes (p : Five) (u : IntegralDual p.keys) : Prop where
  a41 : amp u 4 1 = 9*p.sym1 id
  a42 : amp u 4 2 = 7*second p
  a43 : p.sym1 id = 0 → amp u 4 3 = p.sym3 id
  a23 : amp u 2 3 = 9*p.sym3 id

theorem amplitudes (p : Five) (u : IntegralDual p.keys) (hc : p.keys.card = 5) :
    Amplitudes p u := by
  obtain ⟨h₁,h₃⟩ := first_high p u hc
  obtain ⟨h₂,h₄⟩ := next_high p u hc
  have ht (r j : ℕ) (hr : r < 5) (hj : r+j < 11) :
      amp u r j = (r.factorial:F)/(r+j).factorial * slot u r (r+j) :=
    amp_eq (by rw [hc]; exact hr) hj
  constructor
  · rw [ht 4 1 (by decide) (by decide),show 4+1 = 5 from rfl,h₁]
    exact congrArg (· * p.sym1 id) (by apply (div_eq_iff _).mpr <;> decide)
  · rw [ht 4 2 (by decide) (by decide),show 4+2 = 6 from rfl,h₂]
    exact congrArg (· * second p) (by apply (div_eq_iff _).mpr <;> decide)
  · intro h
    rw [ht 4 3 (by decide) (by decide),show 4+3 = 7 from rfl,h₄ h]
    rw [show ((4:ℕ).factorial:F)/(7:ℕ).factorial = 1 by
      apply (div_eq_iff _).mpr <;> decide,one_mul]
  · rw [ht 2 3 (by decide) (by decide),show 2+3 = 5 from rfl,h₃]
    exact congrArg (· * p.sym3 id) (by apply (div_eq_iff _).mpr <;> decide)

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
