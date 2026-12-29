module

public import Cyc22SquareKeelNoClonereedSkew0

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

theorem unique_reedSkew (i : Fin 8) : ∀ j, frameData (reedSkew i)=frameData (reedSkew j) → i=j := by
  rcases span8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact unique_reedSkew_0
  · exact unique_reedSkew_1
  · exact unique_reedSkew_2
  · exact unique_reedSkew_3
  · exact unique_reedSkew_4
  · exact unique_reedSkew_5
  · exact unique_reedSkew_6
  · exact unique_reedSkew_7

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
