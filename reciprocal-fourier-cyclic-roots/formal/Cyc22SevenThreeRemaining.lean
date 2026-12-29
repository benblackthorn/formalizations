module

public import Cyc22PaleyEightNoSpareTwoZero
import Cyc22BalancedExact

/-!
# The actual ordered (8,9) remainder after the three positive counts

No six-majority assertion enters the unconditional identity.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.ThreeMass

open Legendre.Kary.Signed.Laurent.FourierNewton

variable (q : C22ProjectiveRoot)

/-- Feed the actual one-overlap upper into the existing four-input receiver. -/
theorem three_inputs (p₁ : ExtendSix q 1) (p₂ : ExtendSix q 2) (r : NoSixRepeated q) :
    EightNeeds q :=
  four_inputs q p₁ p₂ r (Balanced.one_count q).le

/-- Exactly the type of the original eight-by-nine field. -/
theorem three_residual (p₁ : ExtendSix q 1) (p₂ : ExtendSix q 2) (r : NoSixRepeated q) :
    (positiveSites q 8 9 \ EightField.deleted).card = 12100 + 2 * 24200 :=
  eight_residual q (three_inputs q p₁ p₂ r)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.ThreeMass
end
