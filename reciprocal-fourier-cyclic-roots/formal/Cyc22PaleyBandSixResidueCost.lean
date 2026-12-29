module

public import Cyc22PaleyBandSixResidueJoin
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

namespace Residues

/-- Masks left after removing the residue family from the skew remainder. -/
@[expose] def remaining (q : C22ProjectiveRoot) := Skew.afterSkew q \ family

theorem decomposition (q : C22ProjectiveRoot) :
    bandTotal 6 = 1011560 + 2 * ((remaining q).card : ℤ) := by
  have h := Finset.card_sdiff_add_card_eq_card (fresh q)
  rw [size] at h
  rw [Skew.contribution q,remaining]
  omega

end Residues

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
