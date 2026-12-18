module

public import ConductorDescent.SmallNorm.SeptDChoice2Part1
public import ConductorDescent.SmallNorm.SeptDChoice2Part2

/-!
# Dihedral time and the choice of test, row 3
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Row 3 contributes 12 bits to the dihedral test selection at slots 0–20525. -/
@[expose]
def indexDChoice2 (i : ℕ) : ℕ :=
  if i < 15360 then indexDChoice2Part1 (i - 0) else
  indexDChoice2Part2 (i - 15360)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
