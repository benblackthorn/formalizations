module

public import ConductorDescent.SmallNorm.SeptLookup

/-!
# Cyclic time and the third comparison, row 1
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Cyclic third contrast table, row 1, slots 0–122 packed in 2-bit fields. -/
@[expose]
def indexCThird0B0 : ℕ :=
    0x410054040540144001445440011404400014150041404100040141010000 +
    0x000000000000000000000000000000000000000000000000000000000005 * 2 ^ 240

/-- Row 1 of the cyclic third contrast table contributes 2 bits at slots 0–122. -/
@[expose]
def indexCThird0 (i : ℕ) : ℕ :=
  (indexCThird0B0 >>> (2 * i)) % 2 ^ 2

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
