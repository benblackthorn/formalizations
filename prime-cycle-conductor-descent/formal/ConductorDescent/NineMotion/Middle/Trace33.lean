module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 33 through 47
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 33 through 47. -/
@[expose] def third33 : List ℕ := eval% ((delta% suggest)
  [488, 728, 740, 824, 852, 866, 908, 914, 929, 1208, 1236, 1250, 1332, 1356,
   1362])

theorem verified33 : series 33 15 = third33 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
