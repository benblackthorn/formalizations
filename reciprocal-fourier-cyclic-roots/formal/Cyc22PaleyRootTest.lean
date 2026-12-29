module

public import Cyc22PaleyNewtonFour
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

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

/-- The roots *outside* the normalized holes 0 and 1. -/
@[expose] def listedRoots (a : F) : Keys :=
  match a.val with
  | 5 => {3,7,8,9}
  | 6 => {5}
  | 7 => {3,10}
  | 8 => {2,9}
  | 9 => {7}
  | 10 => {3,4,5,9}
  | _ => ∅

/-- Eleven small polynomials, nine allowed arguments each. -/
theorem roots_table : ∀ a : F, quarticRoots a = listedRoots a := by decide

theorem only_four : ∀ a : F, 4 ≤ (listedRoots a).card →
    (listedRoots a).card = 4 ∧ (a = 5 ∨ a = 10) := by decide

theorem normalized_negatives {P N : Keys} (b : SplitNine P N)
    {a : F} (h : FourPowers N a) :
    N = listedRoots a ∧ (a = 5 ∨ a = 10) := by
  have ht := quartic_size b h
  have he := roots_cover b h
  rw [roots_table] at ht he
  obtain ⟨hn,hv⟩ := only_four a ht
  exact ⟨Finset.eq_of_subset_of_card_le he (by rw [hn,b.small]),hv⟩

theorem normalized_positive {P N : Keys} (b : SplitNine P N) :
    P = interiorNine \ N := by
  rw [← b.covers,Finset.union_sdiff_cancel_right b.apart]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
