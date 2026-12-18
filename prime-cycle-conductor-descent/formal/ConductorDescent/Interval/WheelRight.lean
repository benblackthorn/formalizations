module

public import ConductorDescent.Interval.WheelProfiles

/-!
# Separation with grade-one populations 412
-/

public section

namespace ConductorDescent.Interval.Wheel

universe u v

open Finset Digits Triad Moment

private theorem start : test (firstRow false) (secondRow false) = true := by
  decide +kernel

private theorem finish : test (firstRow false) (secondRow true) = true := by
  decide +kernel

theorem testRight (j : Bool) : test (firstRow false) (secondRow j) = true := by
  cases j
  · exact start
  exact finish

end ConductorDescent.Interval.Wheel
