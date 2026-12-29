module

public import Cyc22SquareFullCounts
public import Cyc22PaleyEightFieldParent
import Cyc22PaleyEightNoSpareRepeatResidual
import Cyc22SixSingleActual
import Cyc22SixPowerExit
import Mathlib.Data.Finset.Card

/-!
# Original ordered eight-by-nine adjacent field and full positive count
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Adjacent

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Precisely the residual field of the adjacent input. No input record is assumed. -/
theorem eight (q : C22ProjectiveRoot) :
    (positiveSites q 8 9 \ EightField.deleted).card = 12100 + 2 * 24200 :=
  ThreeMass.two_residual q (SixSingle.extend q) (SixPower.extend_two q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Adjacent
end
