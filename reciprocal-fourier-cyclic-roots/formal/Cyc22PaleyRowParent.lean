module

public import Cyc22PaleyMajorCentre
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

private theorem parent_even {U : Shore} {y : F} {b : Bool}
    (h : rowCode (y,b,false) ⊆ U) :
    majorKeys y b ⊆ keys U 0 ∧ ({y} : Keys) ⊆ keys U 1 := by
  have h₀ := subkeys h 0
  have h₁ := subkeys h 1
  simpa only [rowCode,pack_even,pack_odd] using And.intro h₀ h₁

private theorem parent_odd {U : Shore} {y : F} {b : Bool}
    (h : rowCode (y,b,true) ⊆ U) :
    majorKeys y b ⊆ keys U 1 ∧ ({y} : Keys) ⊆ keys U 0 := by
  have h₀ := subkeys h 0
  have h₁ := subkeys h 1
  simpa only [rowCode,pack_even,pack_odd] using And.intro h₁ h₀

theorem row_parent_unique {U : Shore} (hu : U.card = 8) {r s : RowParam}
    (h : rowCode r ⊆ U) (k : rowCode s ⊆ U) : r = s := by
  rcases r with ⟨y,b,o⟩
  rcases s with ⟨z,d,p⟩
  have ht := key_total U
  cases o <;> cases p
  · have hl := Finset.card_le_card (parent_even h).2
    rw [Finset.card_singleton] at hl
    obtain ⟨rfl,rfl⟩ := major_parent_unique (X := keys U 0) (by omega)
      (parent_even h).1 (parent_even k).1
    rfl
  · have h₀ := Finset.card_le_card (parent_even h).1
    have h₁ := Finset.card_le_card (parent_odd k).1
    rw [major_size] at h₀ h₁
    exfalso
    omega
  · have h₀ := Finset.card_le_card (parent_even k).1
    have h₁ := Finset.card_le_card (parent_odd h).1
    rw [major_size] at h₀ h₁
    exfalso
    omega
  · have hl := Finset.card_le_card (parent_odd h).2
    rw [Finset.card_singleton] at hl
    obtain ⟨rfl,rfl⟩ := major_parent_unique (X := keys U 1) (by omega)
      (parent_odd h).1 (parent_odd k).1
    rfl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
