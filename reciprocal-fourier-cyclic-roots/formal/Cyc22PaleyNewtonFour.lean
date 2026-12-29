module

public import Cyc22PaleyPowerSums
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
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

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

theorem quartic_product {N : Keys} {a : F} (hc : N.card = 4) (hs : FourPowers N a) (X : F) :
    quartic24 a X = 24 * ∏ i ∈ N, (X-i) := by
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := Finset.card_eq_four.mp hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs
  have hx : x ∉ ({y,z,w} : Keys) := by simp [hxy,hxz,hxw]
  have hy : y ∉ ({z,w} : Keys) := by simp [hyz,hyw]
  have hz : z ∉ ({w} : Keys) := by simp [hzw]
  simp only [Finset.sum_insert hx,Finset.sum_insert hy,Finset.sum_insert hz,
    Finset.sum_singleton,← add_assoc] at h₁ h₂ h₃ h₄
  have he := expansion_product x y z w X
  rw [h₁,h₂,h₃,h₄,expansion_diagonal] at he
  rw [he,Finset.prod_insert hx,Finset.prod_insert hy,Finset.prod_insert hz,
    Finset.prod_singleton,← mul_assoc,← mul_assoc,← mul_assoc]

/-- Interior residues annihilating the given quartic. -/
@[expose] def quarticRoots (a : F) : Keys :=
  interiorNine.filter fun x => quartic24 a x = 0

theorem roots_cover {P N : Keys} (b : SplitNine P N) {a : F} (hs : FourPowers N a) :
    N ⊆ quarticRoots a := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨?_,?_⟩
  · rw [← b.covers]
    exact Finset.mem_union.mpr (.inr hx)
  · rw [quartic_product b.small hs,
      Finset.prod_eq_zero (f := fun i : F => x-i) hx (sub_self x),mul_zero]

theorem quartic_size {P N : Keys} (b : SplitNine P N) {a : F} (hs : FourPowers N a) :
    4 ≤ (quarticRoots a).card := by
  rw [← b.small]
  exact Finset.card_le_card (roots_cover b hs)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
