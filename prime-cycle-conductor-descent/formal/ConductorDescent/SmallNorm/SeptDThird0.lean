module

public import ConductorDescent.SmallNorm.SeptLookup

/-!
# Dihedral time and the third comparison, row 1
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Dihedral third contrast table, row 1, slots 0–90 packed in 2-bit fields. -/
@[expose]
def indexDThird0B0 : ℕ :=
    0x000000000000001051144040500150004545140114144510010000010415

/-- Row 1 of the dihedral third contrast table contributes 2 bits at slots 0–90. -/
@[expose]
def indexDThird0 (i : ℕ) : ℕ :=
  (indexDThird0B0 >>> (2 * i)) % 2 ^ 2

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
