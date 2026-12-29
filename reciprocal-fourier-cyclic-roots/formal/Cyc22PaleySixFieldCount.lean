module

public import Cyc22PaleySixFieldDecode
public import Cyc22PaleyFourCount
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem six_seven_count (q : C22ProjectiveRoot) : (positiveSites q 6 7).card = 12100 := by
  rw [← Fintype.card_coe,← Fintype.card_congr (SixField.bijection q)]
  change Fintype.card ((F × Fin 10) × (F × Fin 5 × Bool)) = 12100
  simp only [Fintype.card_prod,ZMod.card,Fintype.card_fin,Fintype.card_bool]

/-- This field has no hidden (6,7) premise. -/
abbrev ThreeAdjacentCounts (q : C22ProjectiveRoot) : Prop :=
  ∀ m n : ℕ, ((m,n) = (7,8) ∨ (m,n) = (8,9) ∨ (m,n) = (9,10)) →
    (positiveSites q m n).card = chartCount m n

theorem four_of_three_adjacent {q : C22ProjectiveRoot}
    (h : ThreeAdjacentCounts q) : FourAdjacentCounts q := by
  intro m n hs
  rcases hs with hs|hs
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact six_seven_count q
  · exact h m n hs

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
