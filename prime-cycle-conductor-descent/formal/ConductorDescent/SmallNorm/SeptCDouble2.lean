module

public import ConductorDescent.SmallNorm.SeptLookup

/-!
# Cyclic time and repeated single edges, row 3
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Cyclic duplicate table, row 3, slots 0–343 packed in 1-bit fields. -/
@[expose]
def indexCDouble2B0 : ℕ :=
    0x529c8443c922d17f9188a8214f19c3bb60b0b100ca3c200128c450540901 +
    0x00000000000000000000000000000000000a4515fd8bce150ec440708d18 * 2 ^ 240

/-- Row 3 of the cyclic duplicate table contributes one bit at slots 0–343. -/
@[expose]
def indexCDouble2 (i : ℕ) : ℕ :=
  (indexCDouble2B0 >>> (1 * i)) % 2 ^ 1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
