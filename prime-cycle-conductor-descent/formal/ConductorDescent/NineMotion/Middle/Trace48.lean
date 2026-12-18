module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 48 through 62
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 48 through 62. -/
@[expose] def third48 : List ℕ := eval% ((delta% suggest)
  [1377, 1418, 1425, 1580, 1586, 1610, 1617, 1670, 1673, 1797, 2168, 2228, 2252,
   2258,
   2273])

theorem verified48 : series 48 15 = third48 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
