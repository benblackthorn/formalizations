module

public import ConductorDescent.NineMotion.FoldTest
import Mathlib.Tactic.IntervalCases

/-!
# Checking spans four through twenty-four

The computation uses only lists of at most seven possible
levels and positive weights summing to six on each row.
-/

public section

namespace ConductorDescent.NineMotion.Fold

private theorem span4 : check 4 = true := by decide +kernel

private theorem span5 : check 5 = true := by decide +kernel

private theorem span6 : check 6 = true := by decide +kernel

private theorem span7 : check 7 = true := by decide +kernel

private theorem span8 : check 8 = true := by decide +kernel

private theorem span9 : check 9 = true := by decide +kernel

private theorem span10 : check 10 = true := by decide +kernel

private theorem span11 : check 11 = true := by decide +kernel

private theorem span12 : check 12 = true := by decide +kernel

private theorem span13 : check 13 = true := by decide +kernel

private theorem span14 : check 14 = true := by decide +kernel

private theorem span15 : check 15 = true := by decide +kernel

private theorem span16 : check 16 = true := by decide +kernel

private theorem span17 : check 17 = true := by decide +kernel

private theorem span18 : check 18 = true := by decide +kernel

private theorem span19 : check 19 = true := by decide +kernel

private theorem span20 : check 20 = true := by decide +kernel

private theorem span21 : check 21 = true := by decide +kernel

private theorem span22 : check 22 = true := by decide +kernel

private theorem span23 : check 23 = true := by decide +kernel

private theorem span24 : check 24 = true := by decide +kernel

theorem checked {w : ℕ} (hl : 4 ≤ w) (hh : w ≤ 24) : check w = true := by
  interval_cases w
  · exact span4
  · exact span5
  · exact span6
  · exact span7
  · exact span8
  · exact span9
  · exact span10
  · exact span11
  · exact span12
  · exact span13
  · exact span14
  · exact span15
  · exact span16
  · exact span17
  · exact span18
  · exact span19
  · exact span20
  · exact span21
  · exact span22
  · exact span23
  · exact span24

end ConductorDescent.NineMotion.Fold
