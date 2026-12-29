module

public import Cyc22SquareKeelBreeze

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

private theorem firm0 : rigid 0 := by unfold rigid; decide +kernel
private theorem firm1 : rigid 1 := by unfold rigid; decide +kernel
private theorem firm2 : rigid 2 := by unfold rigid; decide +kernel
private theorem firm3 : rigid 3 := by unfold rigid; decide +kernel
private theorem firm4 : rigid 4 := by unfold rigid; decide +kernel
private theorem firm5 : rigid 5 := by unfold rigid; decide +kernel
private theorem firm6 : rigid 6 := by unfold rigid; decide +kernel
private theorem firm7 : rigid 7 := by unfold rigid; decide +kernel
private theorem firm8 : rigid 8 := by unfold rigid; decide +kernel
private theorem firm9 : rigid 9 := by unfold rigid; decide +kernel
private theorem firm10 : rigid 10 := by unfold rigid; decide +kernel
private theorem firm11 : rigid 11 := by unfold rigid; decide +kernel

theorem rigid_all (i : Fin 12) : rigid i := by
  rcases reed_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact firm0
  · exact firm1
  · exact firm2
  · exact firm3
  · exact firm4
  · exact firm5
  · exact firm6
  · exact firm7
  · exact firm8
  · exact firm9
  · exact firm10
  · exact firm11

theorem frame_rigid {x y : FullFrame} {i j : Fin 12}
    (b : x.1=y.1) (h : x.2.1=y.2.1)
    (r : travel (fullMap x) (reed i).keys=travel (fullMap y) (reed j).keys) :
    x=y := by
  rw [project,project,h] at r
  have e := travel_cancel _ r
  exact Prod.ext b (Prod.ext h (rigid_all i _ j _ e).2)

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
