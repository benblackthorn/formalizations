module

public import Cyc22SquareKeelWhole65

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Pair
open Hub.InColors.Gallery

/-- The coefficient two here is only the opposite strict ordering. -/
theorem width_nine {q : ℂ} (hq : IsPrimitiveRoot q 22) : Wt q 9=8712000 := by
  rw [Loose.weight_after_twins hq,tier65_card hq]; norm_num

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
