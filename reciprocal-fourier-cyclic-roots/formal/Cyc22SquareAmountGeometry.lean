module

public import Cyc22GapThreeSquareGeometry
public import Cyc22GapTwoLocalGeometry

public section

open scoped BigOperators Classical

namespace Cyc22.Rect

namespace Grading

namespace Regular

open Cyc22.Shared93 Cyc22.Shared93.Dual Cyc22.Shared93.Orbit Cyc22.GapThree
open Cyc22.GapTwo.LocalRoute

/-- Sum of signed orbit contributions of the admitted square cells. -/
@[expose] noncomputable def amount (q : ℂ) (m : ℕ) : ℤ :=
  ∑ p∈admitted m m,Orbit.signed q p

end Regular

end Grading

end Cyc22.Rect
