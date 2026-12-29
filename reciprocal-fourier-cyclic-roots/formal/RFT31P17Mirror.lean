module

public import RFT31P17Bands

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

variable {R : Type} [CommRing R] {y z : R}

/-- First set of exponents reflected about zero modulo thirteen. -/
abbrev eMirror (y : R) := y ^ 11 + y ^ 8 + y ^ 7
/-- Second set of exponents reflected about zero modulo thirteen. -/
abbrev fMirror (y : R) := y ^ 9 + y ^ 6 + y ^ 5 + y ^ 3 + y ^ 2 + y

/-- Sum of the first twelve positive powers. -/
abbrev cross (y : R) :=
  y + y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6 +
    y ^ 7 + y ^ 8 + y ^ 9 + y ^ 10 + y ^ 11 + y ^ 12

theorem mirror_power (hy : y ^ 13 = 1) (hz : y * z = 1) (n : ℕ) (hn : n ≤ 13) :
    z ^ n = y ^ (13 - n) := by
  calc
    _ = y ^ 13 * z ^ n := by rw [hy, one_mul]
    _ = y ^ (13 - n) * (y * z) ^ n := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
    _ = _ := by rw [hz, one_pow, mul_one]

theorem mirror_e (hy : y ^ 13 = 1) (hz : y * z = 1) :
    ePoly z = eMirror y := by
  rw [ePoly, mirror_power hy hz 2 (by decide), mirror_power hy hz 5 (by decide),
    mirror_power hy hz 6 (by decide)]

theorem mirror_f (hy : y ^ 13 = 1) (hz : y * z = 1) :
    fPoly z = fMirror y := by
  rw [fPoly, mirror_power hy hz 4 (by decide), mirror_power hy hz 7 (by decide),
    mirror_power hy hz 8 (by decide), mirror_power hy hz 10 (by decide),
    mirror_power hy hz 11 (by decide), mirror_power hy hz 12 (by decide)]
  change y ^ 9 + y ^ 6 + y ^ 5 + y ^ 3 + y ^ 2 + y ^ 1 = _
  rw [pow_one]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
