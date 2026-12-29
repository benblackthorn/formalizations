module

public import Cyc22PaleyBandSixCubicFresh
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

namespace Cubic

/-- Residue residual masks outside the cubic family. -/
@[expose] def remaining (q : C22ProjectiveRoot) := Residues.remaining q \ family

/-- Every omitted label here is still a specific physical ordered pair.
No subtraction by a prescribed final band value occurs. -/
theorem decomposition (q : C22ProjectiveRoot) :
    bandTotal 6 = 1447160 + 2 * ((remaining q).card : ℤ) := by
  have h := Finset.card_sdiff_add_card_eq_card (fresh q)
  rw [size] at h
  rw [Residues.decomposition q,remaining]
  omega

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
