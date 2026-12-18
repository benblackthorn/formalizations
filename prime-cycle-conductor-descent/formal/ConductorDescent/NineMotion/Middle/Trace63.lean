module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 63 through 77
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 63 through 77. -/
@[expose] def third63 : List ℕ := eval% ((delta% suggest)
  [2348, 2354, 2385, 2438, 2588, 2602, 2609, 2630, 2633, 2693, 2819, 3098, 3110,
   3113,
   3141])

theorem verified63 : series 63 15 = third63 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
