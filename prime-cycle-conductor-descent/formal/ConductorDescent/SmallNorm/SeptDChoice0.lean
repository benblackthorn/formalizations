module

public import ConductorDescent.SmallNorm.SeptDChoice0Part1
public import ConductorDescent.SmallNorm.SeptDChoice0Part2

/-!
# Dihedral time and the choice of test, row 1
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Row 1 contributes 12 bits to the dihedral test selection at slots 0–20525. -/
@[expose]
def indexDChoice0 (i : ℕ) : ℕ :=
  if i < 15360 then indexDChoice0Part1 (i - 0) else
  indexDChoice0Part2 (i - 15360)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
