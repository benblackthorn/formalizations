module

public import Cyc22SquareKeelReserveF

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

theorem high_all (r : Kind) (x : Key) : cut6 r x := by
  cases r with
  | none => exact group_0 x
  | some j =>
    have cut : ∀ i : Fin 5,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
    rcases cut j with rfl|rfl|rfl|rfl|rfl
    · exact group_1 x
    · exact group_2 x
    · exact group_3 x
    · exact group_4 x
    · exact group_5 x

theorem reduced_header {a : Head} (h : a.ok) (v : a.first=0) :
    ∃ i,(proposal i).1=a := by
  obtain ⟨r,i,j,w⟩ := a
  exact high_all r i j h.1.1 w h.1.2 h.2 v

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
