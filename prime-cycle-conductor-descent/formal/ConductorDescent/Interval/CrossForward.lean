module

public import ConductorDescent.Interval.CrossCheck
public import ConductorDescent.Interval.WheelProfiles

/-!
# The forward order of the four population pairs

Here the first displayed nonzero population in the row
0125 is 241 or 412.
-/

public section

namespace ConductorDescent.Interval.Cross

open Wheel (firstRow secondRow)

private theorem case00 : test (firstRow false) (secondRow false) = true := by
  decide +kernel

private theorem case01 : test (firstRow false) (secondRow true) = true := by
  decide +kernel

private theorem case10 : test (firstRow true) (secondRow false) = true := by
  decide +kernel

private theorem case11 : test (firstRow true) (secondRow true) = true := by
  decide +kernel

theorem forward (i j : Bool) : test (firstRow i) (secondRow j) = true := by
  cases i <;> cases j
  · exact case00
  · exact case01
  · exact case10
  exact case11

end ConductorDescent.Interval.Cross
