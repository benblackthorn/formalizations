module

public import Cyc22PaleyNineComplete
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem seven_nine_count (q : C22ProjectiveRoot) :
    (positiveSites q 7 9).card = 9680 := by
  rw [nine_sites,column_shadow_count]

/-- Required counts apart from seven by ten and seven by nine. -/
abbrev NineCounts (q : C22ProjectiveRoot) : Prop :=
  ∀ m n : ℕ, RemainingShape m n → (m,n) ≠ (7,10) → (m,n) ≠ (7,9) →
    (positiveSites q m n).card = chartCount m n

theorem ten_of_nine {q : C22ProjectiveRoot} (h : NineCounts q) : TenCounts q := by
  intro m n hs he
  by_cases e : (m,n) = (7,9)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact seven_nine_count q
  · exact h m n hs he e

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
