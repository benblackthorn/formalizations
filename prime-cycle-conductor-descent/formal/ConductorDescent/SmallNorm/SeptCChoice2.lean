module

public import ConductorDescent.SmallNorm.SeptCChoice2Part1
public import ConductorDescent.SmallNorm.SeptCChoice2Part2

/-!
# Cyclic time and the choice of test, row 3
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Row 3 contributes 12 bits to the cyclic test selection at slots 0–20525. -/
@[expose]
def indexCChoice2 (i : ℕ) : ℕ :=
  if i < 15360 then indexCChoice2Part1 (i - 0) else
  indexCChoice2Part2 (i - 15360)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
