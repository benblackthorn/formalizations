module

public import Cyc22PaleyBandSixBalancedFresh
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

namespace Balanced

open Residues (squares)

/-- Cubic residual masks outside the balanced family. -/
@[expose] def remaining (q : C22ProjectiveRoot) := Cubic.remaining q \ family

/-- No price is assigned to unclassified labels. Each contributes
exactly one directed unit by the existing physical loss cap. -/
theorem decomposition (q : C22ProjectiveRoot) :
    bandTotal 6 = 1456840 + 2 * ((remaining q).card : ℤ) := by
  have h := Finset.card_sdiff_add_card_eq_card (fresh q)
  rw [size] at h
  rw [Cubic.decomposition q,remaining]
  omega

theorem exact_iff (q : C22ProjectiveRoot) :
    bandTotal 6 = 1456840 ↔ remaining q = ∅ := by
  rw [decomposition q,← Finset.card_eq_zero]
  omega

end Balanced

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
