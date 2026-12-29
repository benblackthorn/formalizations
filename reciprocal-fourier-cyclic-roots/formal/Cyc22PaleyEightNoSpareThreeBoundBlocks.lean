module

public import Cyc22PaleyEightNoSpareThreeCount
public import Cyc22SevenZeroSplit

import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.SevenOne

namespace ThreeMass

variable (q : C22ProjectiveRoot)

/-- Exact public seven-frequency field, before deletion. -/
theorem seven : (zeroSeven q).card = 12100 := by
  rw [zeroSeven]
  exact EightField.NoSpare.FourCut.seven_count q

/-- Exact public three-double field, before deletion. -/
theorem three : (zeroSix q).card = 24200 := by
  rw [zeroSix]
  exact EightField.NoSpare.ThreeCut.six_three_count q

end ThreeMass

end C22Incidence.SevenOne

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
