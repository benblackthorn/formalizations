module

public import ConductorDescent.Interval.WheelProfiles

/-!
# Separation with grade-one populations 241
-/

public section

namespace ConductorDescent.Interval.Wheel

universe u v

open Finset Digits Triad Moment

private theorem start : test (firstRow true) (secondRow false) = true := by
  decide +kernel

private theorem finish : test (firstRow true) (secondRow true) = true := by
  decide +kernel

theorem testLeft (j : Bool) : test (firstRow true) (secondRow j) = true := by
  cases j
  · exact start
  exact finish

end ConductorDescent.Interval.Wheel
