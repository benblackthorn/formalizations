module

public import Cyc22SquareKeelNoClonereedSkew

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

theorem ticket_pull (b d : Bool) :
    ∀ i j,frameData (ticket b d i)=frameData (ticket b d j) → i=j := by
  cases b <;> cases d
  · exact unique_wood
  · exact unique_reedAP
  · exact unique_steel
  · exact unique_reedSkew

/-- Every integral test for the given table entry and anchor vanishes. -/
@[expose] def hit65 (p : Token) (b : Bool) : Prop :=
  ∀ t : Key,integral5 p.1.dock (Harbor.anchor b) p.2 t=0

theorem stamp_of_hit {p : Token} {b : Bool} (h : hit65 p b) :
    stamp p.1 p.2 b=true := decide_eq_true h

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
