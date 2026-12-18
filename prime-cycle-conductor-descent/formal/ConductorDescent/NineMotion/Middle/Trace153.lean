module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 153 through 167
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 153 through 167. -/
@[expose] def third153 : List ℕ := eval% ((delta% suggest)
  [169992, 172224, 172560, 176130, 180496, 181252, 182274, 198016, 200992,
   201736, 205072, 206850, 214018, 269440,
   272128])

theorem verified153 : series 153 15 = third153 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
