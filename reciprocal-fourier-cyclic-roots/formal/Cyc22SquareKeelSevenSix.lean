module

public import Cyc22SquareKeelCoverage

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem tier76_card {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (tier q 7 6).card=435600 := by
  rw [tier_eq hq,Finset.card_union_of_disjoint no_common,sheets_size,pins_size]

theorem weight_after_pair {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    Wt q 9=1113200+2*(((tier q 7 5).card:ℤ)+((tier q 6 5).card:ℤ)) := by
  rw [original_nine_weight hq,tier76_card hq]
  norm_num
  ring

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
