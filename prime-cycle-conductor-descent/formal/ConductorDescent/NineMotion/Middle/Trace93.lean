module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 93 through 107
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 93 through 107. -/
@[expose] def third93 : List ℕ := eval% ((delta% suggest)
  [8348, 8362, 8369, 8474, 8486, 8726, 8741, 16476, 16490, 16538, 16550, 16662,
   16910, 44544,
   46336])

theorem verified93 : series 93 15 = third93 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
