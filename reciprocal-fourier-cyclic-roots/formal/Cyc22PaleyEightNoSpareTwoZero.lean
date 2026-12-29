module

public import Cyc22PaleyEightNoSpareTwoClosed
public import Cyc22PaleyEightNoSpareThreeExact

import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.SevenOne

namespace ThreeMass

variable (q : C22ProjectiveRoot)

/-- Only four inputs still needed here. The two separate six-row
extension problems are not inferred from the lower bound. -/
theorem four_inputs (p₁ : ExtendSix q 1) (p₂ : ExtendSix q 2)
    (r : NoSixRepeated q) (u : (balancedOne q).card ≤ 24200) :
    EightNeeds q :=
  inputs q p₁ p₂ r (EightField.NoSpare.TwoCut.no_six_two q) u

end ThreeMass

end C22Incidence.SevenOne

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
