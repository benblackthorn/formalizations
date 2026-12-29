module

public import Cyc22PaleyFourBijection
import Mathlib.Data.Finset.Card
public import Cyc22PaleyFiveCount

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- The four remaining simple counts are now all adjacent.
FiveBands and CentralMirror are independent obligations. -/
abbrev FourAdjacentCounts (q : C22ProjectiveRoot) : Prop :=
  ∀ m n : ℕ, ((m,n) = (6,7) ∨ (m,n) = (7,8) ∨ (m,n) = (8,9) ∨ (m,n) = (9,10)) →
    (positiveSites q m n).card = chartCount m n

theorem five_other_of_adjacent {q : C22ProjectiveRoot}
    (h : FourAdjacentCounts q) : FiveOtherCounts q := by
  intro m n hs
  rcases hs with hs|hs
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact four_four_count q
  · exact h m n hs

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
