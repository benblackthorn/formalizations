module

public import Cyc22PaleyUnique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem row_count : (Finset.univ.image rowCode).card = 44 := by
  rw [Finset.card_image_of_injective _ row_injective,Finset.card_univ]
  change Fintype.card (F × Bool × Bool) = 44
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,Fintype.card_bool]

theorem col_count : (Finset.univ.image colCode).card = 22 := by
  rw [Finset.card_image_of_injective _ col_injective,Finset.card_univ]
  change Fintype.card (F × Bool) = 22
  rw [Fintype.card_prod,ZMod.card,Fintype.card_bool]

/-- A direct count of ordered physical pairs. The right side is not
read from chartCount or a list of orbit representatives. -/
theorem seven_ten_count (q : C22ProjectiveRoot) :
    (positiveSites q 7 10).card = 968 := by
  rw [seven_ten_sites,Finset.card_product,row_count,col_count]

/-- Required positive-site counts apart from the seven-by-ten case. -/
abbrev TenCounts (q : C22ProjectiveRoot) : Prop :=
  ∀ m n : ℕ, RemainingShape m n → (m,n) ≠ (7,10) →
    (positiveSites q m n).card = chartCount m n

theorem eleven_of_ten {q : C22ProjectiveRoot} (h : TenCounts q) : ElevenCounts q := by
  intro m n hs
  by_cases e : (m,n) = (7,10)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact seven_ten_count q
  · exact h m n hs e

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
