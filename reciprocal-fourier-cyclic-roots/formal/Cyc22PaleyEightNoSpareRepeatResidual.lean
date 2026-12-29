module

public import Cyc22PaleyEightNoSpareRepeatClosed
public import Cyc22SevenThreeRemaining

import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.SevenOne

namespace ThreeMass

variable (q : C22ProjectiveRoot)

/-- Only the two disjoint-column parent suppliers are hypotheses. -/
theorem two_residual (p₁ : ExtendSix q 1) (p₂ : ExtendSix q 2) :
    (positiveSites q 8 9 \ EightField.deleted).card = 12100 + 2 * 24200 :=
  three_residual q p₁ p₂ (EightField.NoSpare.Repeated.no_six_repeated q)

end ThreeMass

end C22Incidence.SevenOne

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
