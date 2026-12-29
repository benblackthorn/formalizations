module

public import Cyc22DigitsLabelCentralFlatPunctureSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem stem_unique (i j : Fin 6) : stem i = stem j → i = j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem no_crossing (i j : Fin 6) : stem i ≠ reflected (stem j) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Frame stem or its reflection according to the orientation bit. -/
@[expose] def directedStem (p : Fin 6 × Bool) : Keys :=
  if p.2 then stem p.1 else reflected (stem p.1)

/-- All orientations of the generic stems. -/
abbrev genericBank := Finset.univ.image directedStem

theorem directed_unique : Function.Injective directedStem := by
  rintro ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c
  · change reflected (stem i) = reflected (stem j) → _
    intro h
    have he := congrArg reflected h
    rw [reflected_twice,reflected_twice] at he
    exact Prod.ext (stem_unique _ _ he) rfl
  · exact fun h => False.elim (no_crossing j i h.symm)
  · exact fun h => False.elim (no_crossing i j h)
  · exact fun h => Prod.ext (stem_unique _ _ h) rfl

theorem generic_members {C : Keys} : C ∈ genericBank ↔ GenericChart C := by
  rw [genericBank,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,b⟩,_,he⟩
    refine ⟨i,?_⟩
    cases b
    · exact .inr he.symm
    · exact .inl he.symm
  · rintro ⟨i,h|h⟩
    · exact ⟨(i,true),Finset.mem_univ _,h.symm⟩
    · exact ⟨(i,false),Finset.mem_univ _,h.symm⟩

theorem generic_size : genericBank.card = 12 := by
  rw [genericBank,Finset.card_image_of_injective _ directed_unique,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin]
  decide

theorem reflected_bad_sum : ¬GoodSum reflectedPuncture := by
  rw [reflected_labels]
  intro h
  apply h.2
  rw [charges_four (a := 3) (b := 7) (c := 8) (d := 9)
    (by decide) (by decide) (by decide)]
  decide

theorem GenericChart.no_orbit {C : Keys} (h : GenericChart C) : ¬SameOrbit C punctured := by
  rintro (e|e)
  · subst C
    exact reflected_bad_sum h.reverse.conditions.2
  · subst C
    exact reflected_bad_sum h.conditions.2

theorem GenericChart.not_fixed {C : Keys} (h : GenericChart C) : C ≠ symmetricFour := by
  rintro rfl
  exact h.conditions.1 symmetric_values.1

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
