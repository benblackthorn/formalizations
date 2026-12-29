module

public import RFT31RigidHistogram

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

theorem third {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 9) : 1 + ξ ^ 3 + ξ ^ 6 = 0 := by
  have hn : ξ ^ 3 - 1 ≠ 0 :=
    sub_ne_zero.mpr (hξ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hz : (ξ ^ 3 - 1) * (1 + ξ ^ 3 + ξ ^ 6) = 0 := by
    calc
      _ = ξ ^ 9 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hξ.pow_eq_one
  exact (mul_eq_zero.mp hz).resolve_left hn

theorem uniform_eval {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 9) :
    (∑ d : Phase, (uniform d : ℂ) * ξ ^ d.val) = -1 := by
  rw [on_colors]
  change ((2 : ℤ) : ℂ) * ξ ^ 0 + ((3 : ℤ) : ℂ) * ξ ^ 1 + ((3 : ℤ) : ℂ) * ξ ^ 2 +
    ((3 : ℤ) : ℂ) * ξ ^ 3 + ((3 : ℤ) : ℂ) * ξ ^ 4 + ((3 : ℤ) : ℂ) * ξ ^ 5 +
    ((3 : ℤ) : ℂ) * ξ ^ 6 + ((3 : ℤ) : ℂ) * ξ ^ 7 + ((3 : ℤ) : ℂ) * ξ ^ 8 = -1
  calc
    _ = 3 * (1 + ξ + ξ ^ 2) * (1 + ξ ^ 3 + ξ ^ 6) - 1 := by
      norm_num; ring
    _ = -1 := by rw [third hξ]; ring

/-- Three times the difference of the sixth and third powers. -/
noncomputable abbrev jump (ξ : ℂ) : ℂ := 3 * (ξ ^ 6 - ξ ^ 3)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
