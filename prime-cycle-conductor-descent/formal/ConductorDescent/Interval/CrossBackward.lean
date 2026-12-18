module

public import ConductorDescent.Interval.CrossCheck
public import ConductorDescent.Interval.WheelProfiles

/-!
# The reverse order of the four population pairs

Here the first displayed nonzero population in the row
0125 is 214 or 421.
-/

public section

namespace ConductorDescent.Interval.Cross

open Wheel (firstRow secondRow)

private theorem case00 : test (secondRow false) (firstRow false) = true := by
  decide +kernel

private theorem case01 : test (secondRow false) (firstRow true) = true := by
  decide +kernel

private theorem case10 : test (secondRow true) (firstRow false) = true := by
  decide +kernel

private theorem case11 : test (secondRow true) (firstRow true) = true := by
  decide +kernel

theorem backward (i j : Bool) : test (secondRow i) (firstRow j) = true := by
  cases i <;> cases j
  · exact case00
  · exact case01
  · exact case10
  exact case11

end ConductorDescent.Interval.Cross
