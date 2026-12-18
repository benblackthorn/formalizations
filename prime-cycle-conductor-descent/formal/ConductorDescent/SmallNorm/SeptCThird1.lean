module

public import ConductorDescent.SmallNorm.SeptLookup

/-!
# Cyclic time and the third comparison, row 2
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Cyclic third contrast table, row 2, slots 0–122 packed in 2-bit fields. -/
@[expose]
def indexCThird1B0 : ℕ :=
    0x051051504005451400410410401015151515001114540040050001704414 +
    0x000000000000000000000000000000000000000000000000000000000011 * 2 ^ 240

/-- Row 2 of the cyclic third contrast table contributes 2 bits at slots 0–122. -/
@[expose]
def indexCThird1 (i : ℕ) : ℕ :=
  (indexCThird1B0 >>> (2 * i)) % 2 ^ 2

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
