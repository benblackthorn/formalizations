module

public import ConductorDescent.SmallNorm.SeptCChoice0Part1
public import ConductorDescent.SmallNorm.SeptCChoice0Part2

/-!
# Cyclic time and the choice of test, row 1
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Row 1 contributes 12 bits to the cyclic test selection at slots 0–20525. -/
@[expose]
def indexCChoice0 (i : ℕ) : ℕ :=
  if i < 15360 then indexCChoice0Part1 (i - 0) else
  indexCChoice0Part2 (i - 15360)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
