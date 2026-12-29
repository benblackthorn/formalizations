module

public import Cyc22PaleyOppositeSeed
public import Cyc22PaleySignedDigit
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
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

/-- The six realised scalar pairs (η(z),η(z−1)), one witness each. -/
@[expose] def digitTypes : Keys := {0,1,2,3,4,7}

/-- Residues matching both the current and previous signed digits. -/
@[expose] def digitFibre (u : F) : Keys :=
  Finset.univ.filter fun z =>
    signedDigit z = signedDigit u ∧ signedDigit (z-1) = signedDigit (u-1)

/-- Determinant testing collinearity of three consecutive-digit pairs. -/
@[expose] def lineValue (u v z : F) : ℤ :=
  (signedDigit z - signedDigit u)*(signedDigit (v-1)-signedDigit (u-1)) -
  (signedDigit v - signedDigit u)*(signedDigit (z-1)-signedDigit (u-1))

/-- Residues whose consecutive-digit pairs pass the collinearity test. -/
@[expose] def lineSites (u v : F) : Keys :=
  Finset.univ.filter fun z => lineValue u v z = 0

theorem digit_type : ∀ z : F, ∃ u ∈ digitTypes, z ∈ digitFibre u := by decide

theorem digit_fibre_bound : ∀ z : F, (digitFibre z).card ≤ 3 := by decide

theorem oblique_line : ∀ u ∈ digitTypes, ∀ v ∈ digitTypes,
    signedDigit u ≠ signedDigit v → signedDigit (u-1) ≠ signedDigit (v-1) →
      5 ≤ (lineSites u v).card → lineSites u v = oppositeXᶜ := by
  decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
