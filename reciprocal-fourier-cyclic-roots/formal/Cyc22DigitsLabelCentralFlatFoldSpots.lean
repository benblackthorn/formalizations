module

public import Cyc22DigitsLabelCentralFlatOccupancies
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The midpoint must count twice, not once. -/
abbrev symmetricSpots (x : F) := spot x + spot (1-x)

theorem charge_orbit {x y : F} (he : chargeAt x = chargeAt y) :
    symmetricSpots x = symmetricSpots y := by
  have h : (x-y)*(x+y-1) = 0 := by
    rw [show (x-y)*(x+y-1) = chargeAt x - chargeAt y by unfold chargeAt; ring,he,sub_self]
  rcases mul_eq_zero.mp h with h₁|h₂
  · rw [sub_eq_zero.mp h₁]
  · have hx := (eq_sub_iff_add_eq).mpr (sub_eq_zero.mp h₂)
    change x = 1-y at hx
    rw [symmetricSpots,hx,sub_sub_cancel,add_comm]

/-- Either inverse produces the same two integral spots. -/
@[expose] def chargeSpots (a : F) : CoeffRow := by
  classical
  exact if h : ∃ i : F, chargeAt i = a then symmetricSpots h.choose else 0

theorem chargeSpots_value (a : F) : chargeSpots (chargeAt a) = symmetricSpots a := by
  classical
  have h : ∃ i, chargeAt i = chargeAt a := ⟨a,rfl⟩
  rw [chargeSpots,dite_eq_left h]
  exact charge_orbit h.choose_spec

/-- Charges of the residues after multiplication by a given scale. -/
@[expose] def weights (C : Keys) (s : F) := C.image (fun a => chargeAt (a*s))

theorem reflected_charge_sum {C : Keys} {s : F} (h : (weights C s).card = C.card) :
    (∑ x ∈ weights C s, chargeSpots x) = ∑ a ∈ C, symmetricSpots (a*s) := by
  rw [weights,Finset.sum_image (Finset.card_image_iff.mp h)]
  simp only [chargeSpots_value]

theorem back_to_drift {C : Keys} {s t : F} (h : s+t = 1)
    (hs : (weights C s).card = C.card) (ht : (weights C t).card = C.card)
    (he : weights C s = weights C t) :
    drift C s = drift C t := by
  have hx : (∑ a ∈ C, symmetricSpots (a*s)) = ∑ a ∈ C, symmetricSpots (a*t) := by
    rw [← reflected_charge_sum hs,← reflected_charge_sum ht,he]
  have h₁ (a : F) : 1+a*(s-1) = 1-a*t := by rw [← h]; ring
  have h₂ (a : F) : 1+a*(t-1) = 1-a*s := by rw [← h]; ring
  simp only [symmetricSpots,Finset.sum_add_distrib] at hx
  simp only [drift,h₁,h₂,Finset.sum_sub_distrib]
  exact sub_eq_sub_iff_add_eq_add.mpr hx

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
