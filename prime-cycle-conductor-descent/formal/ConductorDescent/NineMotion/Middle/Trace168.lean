module

public import ConductorDescent.NineMotion.Middle.Traces

/-!
# Autocorrelations from mask 168 through 182
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Dilated autocorrelation records for mask indices 168 through 182. -/
@[expose] def third168 : List ℕ := eval% ((delta% suggest)
  [273024, 288772, 296320, 303376, 397408, 401488, 543264, 561312, 122881,
   184321, 208897, 313345, 337921, 399361,
   1313281])

theorem verified168 : series 168 15 = third168 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Square
