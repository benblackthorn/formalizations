module

public import Cyc22PaleyEightTotal
public import Cyc22PaleyNineCount

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Required counts excluding the seven-by-ten, seven-by-nine and eight-by-ten cases. -/
abbrev EightCounts (q : C22ProjectiveRoot) : Prop :=
  ∀ m n : ℕ, RemainingShape m n → (m,n) ≠ (7,10) → (m,n) ≠ (7,9) →
    (m,n) ≠ (8,10) → (positiveSites q m n).card = chartCount m n

theorem nine_of_eight {q : C22ProjectiveRoot} (h : EightCounts q) : NineCounts q := by
  intro m n hs hx hy
  by_cases e : (m,n) = (8,10)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact eight_ten_count q
  · exact h m n hs hx hy e

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
