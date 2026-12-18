module

public import ConductorDescent.Interval.CrossSpec
public import ConductorDescent.Interval.WheelProfiles

/-!
# Opposed populations on the two rows

The same four population triples occur as for the rows
0124, but here both orders of each pair must be tested.
-/

public section

namespace ConductorDescent.Interval.Cross

universe u v

open Finset Digits Triad Moment

theorem listed {x y : Third.Row} (mem : (x,y) ∈ Third.pool shape) :
    Wheel.Listed x y ∨ Wheel.Listed y x := by
  have all : ((Third.pool shape).all fun z =>
      decide (Wheel.Listed z.1 z.2 ∨ Wheel.Listed z.2 z.1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ mem)

end ConductorDescent.Interval.Cross
