module

public import ConductorDescent.SmallNorm.SeptCChoice1Part1
public import ConductorDescent.SmallNorm.SeptCChoice1Part2

/-!
# Cyclic time and the choice of test, row 2
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Row 2 contributes 12 bits to the cyclic test selection at slots 0–20525. -/
@[expose]
def indexCChoice1 (i : ℕ) : ℕ :=
  if i < 15360 then indexCChoice1Part1 (i - 0) else
  indexCChoice1Part2 (i - 15360)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
