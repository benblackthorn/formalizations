module

public import Cyc22PaleySubmasks
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (common_fifth)

theorem colour_fifth : ∀ b, ∀ t ∈ colour b, ∀ v ∈ colour b, t^5 = v^5 := by decide

private theorem missing_colour {X : Keys} {y : F} {b : Bool}
    (h : majorKeys y b ⊆ X) (x : F) (hx : x ∈ Xᶜ) : y-x ∈ colour b := by
  by_contra hn
  exact Finset.mem_compl.mp hx (h (major_mem.mpr hn))

/-- Four common omitted sites determine the centre and the sign.
Three would not suffice for the two-centre argument. -/
theorem major_parent_unique {X : Keys} {y z : F} {b d : Bool}
    (hx : X.card ≤ 7) (h : majorKeys y b ⊆ X) (k : majorKeys z d ⊆ X) :
    y = z ∧ b = d := by
  have hc : 4 ≤ (Xᶜ).card := by rw [key_compl]; omega
  have he : y = z := by
    by_contra hn
    have h₁ : ∀ x ∈ Xᶜ, ∀ r ∈ Xᶜ, (y-x)^5 = (y-r)^5 :=
      fun x hi r hj => colour_fifth b _ (missing_colour h x hi) _ (missing_colour h r hj)
    have h₂ : ∀ x ∈ Xᶜ, ∀ r ∈ Xᶜ, (z-x)^5 = (z-r)^5 :=
      fun x hi r hj => colour_fifth d _ (missing_colour k x hi) _ (missing_colour k r hj)
    have ht := common_fifth hn h₁ h₂
    omega
  subst z
  obtain ⟨x,hi⟩ := Finset.card_pos.mp (show 0 < (Xᶜ).card by omega)
  refine ⟨rfl,?_⟩
  by_contra hn
  have t : ∀ b d : Bool, b ≠ d → d = (!b) := by decide
  rw [t b d hn] at k
  exact Finset.disjoint_left.mp (colour_apart b) (missing_colour h x hi)
    (missing_colour k x hi)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
