module

public import ConductorDescent.SmallNorm.SeptLookup

/-!
# Cyclic time and repeated single edges, row 2
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Cyclic duplicate table, row 2, slots 0–343 packed in 1-bit fields. -/
@[expose]
def indexCDouble1B0 : ℕ :=
    0x6f9365619071801a3bc40dd89403cb0040b2f745003c0593343288da3042 +
    0x0000000000000000000000000000000000102c0850147004afcb033135dc * 2 ^ 240

/-- Row 2 of the cyclic duplicate table contributes one bit at slots 0–343. -/
@[expose]
def indexCDouble1 (i : ℕ) : ℕ :=
  (indexCDouble1B0 >>> (1 * i)) % 2 ^ 1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
