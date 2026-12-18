module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 123 through 137
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 123 through 137. -/
@[expose] def third123 : List ℕ := eval% ((delta% suggest)
  [90496, 90688, 91168, 92176, 94216, 100992, 106816, 107040, 108552, 110596,
   115216, 115720, 116740, 118786,
   138496])

theorem verified123 : series 123 15 = third123 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
