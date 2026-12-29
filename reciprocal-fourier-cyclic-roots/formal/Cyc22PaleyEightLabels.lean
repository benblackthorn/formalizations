module

public import Cyc22PaleyEightComplete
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

/-- Both directions on the ordered matrix, for the same q and V.
No assumption on the input sizes is hidden in the right-to-left direction. -/
theorem eight_membership (q : C22ProjectiveRoot) (U V : Shore) :
    (U,V) ∈ firstEight ↔ U.card = 8 ∧ V.card = 10 ∧ Fits (U,V) ∧
      (c22OrderedFourierMinor q U V).rank = 7 := by
  constructor
  · intro hp
    obtain ⟨hu,hv⟩ := mem_shape.mp (Finset.mem_filter.mp (firstEight_sub q hp)).1
    obtain ⟨hf,hl⟩ := firstEight_loss q hp
    rw [loss_sites,hu] at hl
    change (8 : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) = 1 at hl
    exact ⟨hu,hv,hf,by omega⟩
  · rintro ⟨hu,hv,hf,hk⟩
    rw [← eight_sites q]
    refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,hf,?_⟩
    rw [loss_sites]
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)
    omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
