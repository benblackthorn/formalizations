module

public import Cyc22DigitsLabelCentralFlatQuadEntered

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

/-- First elementary symmetric function of the four quartet coordinates. -/
abbrev first4 (y : Quartet) := y.1 + total y.2
/-- Second elementary symmetric function of the four quartet coordinates. -/
abbrev second4 (y : Quartet) :=
  y.1 * total y.2 + y.2 0*y.2 1 + y.2 0*y.2 2 + y.2 1*y.2 2
/-- Third elementary symmetric function of the four quartet coordinates. -/
abbrev third4 (y : Quartet) :=
  y.1 * (y.2 0*y.2 1 + y.2 0*y.2 2 + y.2 1*y.2 2) + y.2 0*y.2 1*y.2 2
/-- Product of the four quartet coordinates. -/
abbrev fourth4 (y : Quartet) := y.1 * y.2 0 * y.2 1 * y.2 2

theorem slot_power {x : F} (hx : x ∈ positions y) (n : ℕ) :
    x^(n+4) = first4 y * x^(n+3) - second4 y * x^(n+2) +
      third4 y * x^(n+1) - fourth4 y * x^n := by
  have he : (x-y.1)*(x-y.2 0)*(x-y.2 1)*(x-y.2 2) = 0 := by
    simp only [positions,Sites,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp
  apply sub_eq_zero.mp
  calc
    _ = x^n*((x-y.1)*(x-y.2 0)*(x-y.2 1)*(x-y.2 2)) := by
      simp only [first4,second4,third4,fourth4,total,pow_add]
      ring
    _ = 0 := by rw [he,mul_zero]

theorem higher (y : Quartet) (l : Four ℤ) (n : ℕ) :
    measure4 y l (n+4) = first4 y * measure4 y l (n+3) -
      second4 y * measure4 y l (n+2) + third4 y * measure4 y l (n+1) -
      fourth4 y * measure4 y l n := by
  have h₀ : y.1 ∈ positions y := Finset.mem_insert_self _ _
  have hi (i : Fin 3) : y.2 i ∈ positions y := Finset.mem_insert_of_mem (in_sites _ _)
  simp only [measure4,slot_power h₀ n,slot_power (hi 0) n,
    slot_power (hi 1) n,slot_power (hi 2) n]
  ring

/-- Normalized quartet measurement at a shifted column index. -/
abbrev coeff4 (y : Quartet) (i : Fin 3) (r : ℕ) :=
  measure4 y (instrument y i) (col i+r) / ((col i+r).factorial : F)

theorem coeff_start (hy : Separated y) (i : Fin 3) :
    coeff4 y i 0 = 1 := by
  have hh := (instrument_filter hy i).2 (col i) (col_limit i)
  change measure4 y (instrument y i) (col i) =
    if col i = col i then ((col i).factorial : F) else 0 at hh
  rw [ite_eq_left rfl] at hh
  rw [coeff4,Nat.add_zero,hh,div_self (unit_fact ((col_limit i).trans (by decide)))]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
