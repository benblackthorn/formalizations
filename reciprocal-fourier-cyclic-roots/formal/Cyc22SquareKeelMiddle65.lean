module

public import Cyc22SquareKeelMiddle65C0
public import Cyc22SquareKeelMiddle65C1
public import Cyc22SquareKeelMiddle65C2
public import Cyc22SquareKeelMiddle65C3
public import Cyc22SquareKeelMiddle65C4
public import Cyc22SquareKeelMiddle65C5
public import Cyc22SquareKeelMiddle65C6
public import Cyc22SquareKeelMiddle65C7
public import Cyc22SquareKeelMiddle65C8
public import Cyc22SquareKeelMiddle65C9
public import Cyc22SquareKeelMiddle65C10
public import Cyc22SquareKeelMiddle65C11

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

theorem lake_guard65 (s : Fin 12) (i : Fin 35) :
    Safe (.plain (Loose.crystal s i)) := by
  have rs : ∀ x : Fin 12,x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨
    x=11 := by decide
  rcases rs s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lake_at_0 i
  · exact lake_at_1 i
  · exact lake_at_2 i
  · exact lake_at_3 i
  · exact lake_at_4 i
  · exact lake_at_5 i
  · exact lake_at_6 i
  · exact lake_at_7 i
  · exact lake_at_8 i
  · exact lake_at_9 i
  · exact lake_at_10 i
  · exact lake_at_11 i

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
