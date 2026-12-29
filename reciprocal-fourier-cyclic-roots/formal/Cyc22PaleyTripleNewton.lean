module

public import Cyc22PaleyTripleProduct
public import Cyc22PaleyCubicConstant
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem raw_newton {S : Keys} (hs : S.card = 4) (X : F) :
    newtonExpansion (unsignedPower S 1) (unsignedPower S 2)
      (unsignedPower S 3) (unsignedPower S 4) X = 24 * rootProduct S X := by
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := Finset.card_eq_four.mp hs
  have hx : x ∉ ({y,z,w} : Keys) := by simp [hxy,hxz,hxw]
  have hy : y ∉ ({z,w} : Keys) := by simp [hyz,hyw]
  have hz : z ∉ ({w} : Keys) := by simp [hzw]
  simp only [unsignedPower,pow_one,Finset.sum_insert hx,Finset.sum_insert hy,
    Finset.sum_insert hz,Finset.sum_singleton,← add_assoc,rootProduct,
    Finset.prod_insert hx,Finset.prod_insert hy,Finset.prod_insert hz,
    Finset.prod_singleton,← mul_assoc]
  exact expansion_product x y z w X

/-- Minus 24 times the first power sum. -/
@[expose] def quarticA (S : Keys) : F := (-24) * unsignedPower S 1

/-- Twelve times the difference of the squared first and second power sums. -/
@[expose] def quarticB (S : Keys) : F :=
  12 * ((unsignedPower S 1)^2 - unsignedPower S 2)

/-- Scaled cubic expression in the first three power sums. -/
@[expose] def quarticC (S : Keys) : F :=
  (-4) * ((unsignedPower S 1)^3 - 3*unsignedPower S 1*unsignedPower S 2 +
    2*unsignedPower S 3)

/-- Newton expression in the first four power sums for the constant coefficient. -/
@[expose] def quarticD (S : Keys) : F :=
  newtonExpansion (unsignedPower S 1) (unsignedPower S 2)
    (unsignedPower S 3) (unsignedPower S 4) 0

theorem cubic_remainder {S : Keys} (hs : S.card = 4) (x : F) :
    24 * rootProduct S x =
      24*x^4 + (quarticA S*x^3 + quarticB S*x^2 + quarticC S*x + quarticD S) := by
  rw [← raw_newton hs]
  unfold quarticA quarticB quarticC quarticD newtonExpansion
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
