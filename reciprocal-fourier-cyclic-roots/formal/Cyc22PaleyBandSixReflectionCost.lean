module

public import Cyc22PaleyBandSixMirrors
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

/-- Live masks outside the three accounted families. -/
@[expose] def outside (q : C22ProjectiveRoot) := live q \ accounted

theorem reflected (q : C22ProjectiveRoot) :
    bandTotal 6 = 943800 + 2 * ((outside q).card : ℤ) := by
  have h := Finset.card_sdiff_add_card_eq_card (account_sub q)
  rw [account_count] at h
  rw [band q,outside]
  omega

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
