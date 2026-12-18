module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 17 through 32
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 17 through 32. -/
@[expose] def third17 : List ℕ := eval% ((delta% suggest)
  [4424, 4738, 4865, 5156, 5186, 5249, 6209, 8368, 8740, 122880, 184320, 208896,
   313344, 337920, 399360,
   1313280])

theorem verified17 : series 17 16 = third17 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
