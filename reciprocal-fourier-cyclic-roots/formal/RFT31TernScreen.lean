module

public import RFT31TernCounts
public import RFT31TriPower
import RFT31RigidMasks

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26

open RigidTrace TripleTrace

variable {ξ ω ζ : ℂ} {w : Word}

theorem center_eval (v : Phase → ℤ) (hp : centered v) (hξ : IsPrimitiveRoot ξ 9) :
    (∑ d : Phase, (v d : ℂ) * ξ ^ d.val) = -1 := by
  rw [flat_eval v hp.1 hξ, hp.2.2, hp.2.1, Int.cast_add, Int.cast_one]
  calc
    _ = ((v 0 : ℂ) + 1) * (1 + ξ ^ 3 + ξ ^ 6) - 1 := by ring
    _ = _ := by rw [third hξ]; ring

theorem zero_guard (hp : checkedWord w) (hξ : IsPrimitiveRoot ξ 9) (ω : ℂ) :
    energy w ξ ω 0 = 1 := by
  have hc : amplitude w ξ ω 0 = -1 := by
    simp only [amplitude, ZMod.val_zero, pow_zero, one_pow, mul_one]
    rw [plain]
    exact center_eval _ hp.1 hξ
  rw [energy, hc]
  simp

theorem half_guard (hp : checkedWord w) (hξ : IsPrimitiveRoot ξ 9)
    (hω : IsPrimitiveRoot ω 26) : energy w ξ ω 13 = 27 := by
  rw [energy]
  rcases ny_value hp.2.1 hξ hω with h | h
  · rw [h, jump_energy hξ]
  · rw [h, map_neg, neg_mul_neg, jump_energy hξ]

theorem lag_guard (hp : checkedWord w) (hξ : IsPrimitiveRoot ξ 9) :
    autocorrelation w ξ 13 = -1 := by
  change (∑ j : Time, ξ ^ (difference w 13 j).val) = -1
  rw [plain]
  exact center_eval _ hp.2.2 hξ

theorem exact_screen (hp : checkedWord w) (hξ : IsPrimitiveRoot ξ 9)
    (hω : IsPrimitiveRoot ω 26) : twoTests (energy w ξ ω) :=
  screen hξ hω w (zero_guard hp hξ ω) (half_guard hp hξ hω) (lag_guard hp hξ)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26
