module

public import Cyc22DigitsLabelCentralFlatJetCompressed

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Order P,Q,G,D,0P,0Q,0D,E,E'. The Paley case is
deliberately not an entry in this list. -/
@[expose] def plainSeed (i : Fin 9) : Keys :=
  ![{1,10,2,9},{1,10,3,8},{0,1,2,8},{1,2,3,5},{0,1,10,2,9},
    {0,1,10,3,8},{0,1,2,3,5},{3,5,7,8,10},{1,2,4,6,9}] i

/-- Leading sign coefficients for the nine indexed cases. -/
abbrev leadInk (i : Fin 9) : F := ![8,5,7,0,7,7,10,0,8] i

theorem lead_at_seed (i : Fin 9) :
    minorAt (plainSeed i) 0 1 2 = leadInk i := by
  fin_cases i <;> decide

theorem lead_two (i : Fin 9) (h : leadInk i = 0) :
    i = 3 ∨ i = 7 := by
  revert h
  fin_cases i <;> decide

theorem first_D : minorAt (plainSeed 3) 0 1 3 = 1 := by decide
theorem second_D : sqMin (plainSeed 3) = 10 := by decide
theorem third_D : cuMin (plainSeed 3) = 9 := by decide

theorem first_E : minorAt (plainSeed 7) 0 1 3 = 7 := by decide
theorem second_E : sqMin (plainSeed 7) = 3 := by decide
theorem third_E : cuMin (plainSeed 7) = 10 := by decide

theorem seed_cut (i : Fin 9) : Cut (plainSeed i) := by
  by_cases h : leadInk i = 0
  · right
    rcases lead_two i h with rfl|rfl
    · rw [first_D,second_D,third_D]
      decide
    · rw [first_E,second_E,third_E]
      decide
  · exact .inl (by rw [lead_at_seed]; exact h)

theorem seed_block (i : Fin 9) : Blocked (plainSeed i) :=
  cut_blocks _ (seed_cut i)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
