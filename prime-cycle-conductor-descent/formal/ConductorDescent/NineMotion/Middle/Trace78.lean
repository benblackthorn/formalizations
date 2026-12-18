module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 78 through 92
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 78 through 92. -/
@[expose] def third78 : List ℕ := eval% ((delta% suggest)
  [3203, 4212, 4268, 4274, 4298, 4305, 4380, 4394, 4425, 4646, 4739, 5157, 5187,
   8300,
   8306])

theorem verified78 : series 78 15 = third78 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
