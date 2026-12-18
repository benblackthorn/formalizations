module

public import ConductorDescent.SmallNorm.SeptLookup

/-!
# Dihedral time and the third comparison, row 3
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Dihedral third contrast table, row 3, slots 0–90 packed in 2-bit fields. -/
@[expose]
def indexDThird2B0 : ℕ :=
    0x000000000000001041110015000114011015400140000400050014145100

/-- Row 3 of the dihedral third contrast table contributes 2 bits at slots 0–90. -/
@[expose]
def indexDThird2 (i : ℕ) : ℕ :=
  (indexDThird2B0 >>> (2 * i)) % 2 ^ 2

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
