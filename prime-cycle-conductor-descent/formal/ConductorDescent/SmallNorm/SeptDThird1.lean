module

public import ConductorDescent.SmallNorm.SeptLookup

/-!
# Dihedral time and the third comparison, row 2
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Dihedral third contrast table, row 2, slots 0–90 packed in 2-bit fields. -/
@[expose]
def indexDThird1B0 : ℕ :=
    0x000000000000001000050400144140001500411441040110004441111015

/-- Row 2 of the dihedral third contrast table contributes 2 bits at slots 0–90. -/
@[expose]
def indexDThird1 (i : ℕ) : ℕ :=
  (indexDThird1B0 >>> (2 * i)) % 2 ^ 2

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
