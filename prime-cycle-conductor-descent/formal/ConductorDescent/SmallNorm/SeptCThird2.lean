module

public import ConductorDescent.SmallNorm.SeptLookup

/-!
# Cyclic time and the third comparison, row 3
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Cyclic third contrast table, row 3, slots 0–122 packed in 2-bit fields. -/
@[expose]
def indexCThird2B0 : ℕ :=
    0x005101414051000000050040400001004404145401415510044414150080 +
    0x000000000000000000000000000000000000000000000000000000000001 * 2 ^ 240

/-- Row 3 of the cyclic third contrast table contributes 2 bits at slots 0–122. -/
@[expose]
def indexCThird2 (i : ℕ) : ℕ :=
  (indexCThird2B0 >>> (2 * i)) % 2 ^ 2

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
