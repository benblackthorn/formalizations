module

public import ConductorDescent.SmallNorm.SeptDChoice1Part1
public import ConductorDescent.SmallNorm.SeptDChoice1Part2

/-!
# Dihedral time and the choice of test, row 2
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Row 2 contributes 12 bits to the dihedral test selection at slots 0–20525. -/
@[expose]
def indexDChoice1 (i : ℕ) : ℕ :=
  if i < 15360 then indexDChoice1Part1 (i - 0) else
  indexDChoice1Part2 (i - 15360)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
