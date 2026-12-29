module

public import RFT31RigidFourier
public import RFT31RigidHistogram

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

theorem half_root {ω : ℂ} (hω : IsPrimitiveRoot ω 26) : ω ^ 13 = -1 := by
  have ht : IsPrimitiveRoot (ω ^ 13) 2 :=
    hω.pow_of_dvd (show (13 : ℕ) ≠ 0 by decide) (by decide)
  exact ht.eq_neg_one_of_two_right

theorem parity_cast (i : Time) : (-1 : ℂ) ^ i.val = (parity i : ℂ) := by
  rw [← periodic_power (show (-1 : ℂ) ^ 2 = 1 by norm_num) i.val]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [parity, h]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
