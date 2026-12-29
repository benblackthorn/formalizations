module

public import Cyc22SquareLoss
public import Cyc22AdjFiveGeometry
public import Cyc22RectVanish

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

namespace Singleton

open Lag.Five

/-- Monic polynomial with the selected keys as its roots. -/
@[expose] def nodePoly (S : Finset Key) (x : Key) : Key := ∏ t ∈ S, (x-t)

namespace Panel.Crest

end Panel.Crest

end Singleton

end Regular

end Grading

end Cyc22.Rect
