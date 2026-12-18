module

public import ConductorDescent.SmallNorm.SeptLookup

/-!
# Cyclic time and repeated single edges, row 1
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Cyclic duplicate table, row 1, slots 0–343 packed in 1-bit fields. -/
@[expose]
def indexCDouble0B0 : ℕ :=
    0x6a488061d881acc82c168612401ba50a05518740060b00df682275b12c42 +
    0x0000000000000000000000000000000000262a0b7b20990d92d0a09c8088 * 2 ^ 240

/-- Row 1 of the cyclic duplicate table contributes one bit at slots 0–343. -/
@[expose]
def indexCDouble0 (i : ℕ) : ℕ :=
  (indexCDouble0B0 >>> (1 * i)) % 2 ^ 1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
