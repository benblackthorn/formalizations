module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 138 through 152
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 138 through 152. -/
@[expose] def third138 : List ℕ := eval% ((delta% suggest)
  [142080, 144448, 145440, 149248, 150144, 150592, 152608, 155968, 157704,
   159748, 165504, 166272, 166464, 168256,
   168480])

theorem verified138 : series 138 15 = third138 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
