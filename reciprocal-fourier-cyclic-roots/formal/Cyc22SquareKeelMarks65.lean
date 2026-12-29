module

public import Cyc22SquareKeelMarkssteel
public import Cyc22SquareKeelMarksreedAP
public import Cyc22SquareKeelMarksreedSkew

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
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

theorem hit_every (b d : Bool) : ∀ i,hit65 (ticket b d i) b := by
  cases b <;> cases d
  · exact hit_wood
  · exact hit_reedAP
  · exact hit_steel
  · exact hit_reedSkew

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
