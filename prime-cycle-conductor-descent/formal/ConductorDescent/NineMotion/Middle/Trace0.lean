module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 0 through 16
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 0 through 16. -/
@[expose] def third0 : List ℕ := eval% ((delta% suggest)
  [928, 1376, 1424, 1616, 1672, 1796, 2272, 2384, 2608, 2632, 2692, 2818, 3112,
   3140, 3202, 3329,
   4304])

theorem verified0 : series 0 17 = third0 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
