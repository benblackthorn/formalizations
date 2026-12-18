module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 108 through 122
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 108 through 122. -/
@[expose] def third108 : List ℕ := eval% ((delta% suggest)
  [47232, 52480, 54016, 54400, 55360, 57984, 58432, 59424, 61456, 73216, 77056,
   78592, 79936, 85120,
   88096])

theorem verified108 : series 108 15 = third108 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
