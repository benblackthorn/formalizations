module

public import Cyc22DigitsLabelCentralPhysical

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- Fitting is retained when the actual square submatrix is
transposed. The primitive root and all physical labels are fixed. -/
theorem rank_ten (q : C22ProjectiveRoot) {U V : Shore}
    (hu : U.card = 11) (hv : V.card = 11) (hf : Fits (U,V)) :
    10 ≤ (c22OrderedFourierMinor q U V).rank := by
  rcases le_total (bandMinority U) (bandMinority V) with ho|ho
  · exact sorted_ten hu hv hf ho
  have h' : Fits (V,U) := by
    change majority V + doubles U ≤ U.card ∧ doubles V + majority U ≤ U.card
    change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card at hf
    omega
  rw [← c22OrderedFourierMinor_rank_swap q U V]
  exact sorted_ten hv hu h' ho

/-- Exactly the central cap on the original fitting 11-squares,
including masks on the edge of the fit region. -/
theorem cap (q : C22ProjectiveRoot) : CentralCap q := by
  rintro ⟨U,V⟩ h
  obtain ⟨hs,hf⟩ := mem_squareMasks.mp h
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  change U.card = 11 at hu
  change V.card = 11 at hv
  have ht := rank_ten q hu hv hf
  rw [loss_sites]
  change (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) ≤ 1
  omega

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
