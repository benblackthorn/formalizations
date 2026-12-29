module

public import Cyc22SquareTenBuckets

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade

theorem distinct_roles {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    Wt q 10 = ((losses q 10).card : ℤ) + 2*((plate q).card : ℤ) := by
  rw [ten_original hq,twice_cards hq]; omega

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
