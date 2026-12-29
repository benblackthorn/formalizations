module

public import RFT31RigidFourier
import RFT31NineParameters

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

/-- Affine reindexing of time followed by phase multiplication. -/
abbrev recode (w : Word) (s : Phase) (u r : Time) : Word :=
  fun j => s * w (u * j + r)

/-- Permutation of time by a unit multiplier and a translation. -/
abbrev affine (u r : Time) (hu : IsUnit u) : Time ≃ Time where
  toFun j := u * j + r
  invFun j := u⁻¹ * (j - r)
  left_inv j := by simp only [add_sub_cancel_right, ← mul_assoc, ZMod.inv_mul_of_unit u hu, one_mul]
  right_inv j := by simp only [← mul_assoc, ZMod.mul_inv_of_unit u hu, one_mul, sub_add_cancel]

/-- Permutation of time by the given unit. -/
abbrev scale (u : Time) (hu : IsUnit u) : Time ≃ Time where
  toFun j := u * j
  invFun j := u⁻¹ * j
  left_inv j := by simp only [← mul_assoc, ZMod.inv_mul_of_unit u hu, one_mul]
  right_inv j := by simp only [← mul_assoc, ZMod.mul_inv_of_unit u hu, one_mul]

theorem rescale {n : ℕ} {ζ : ℂ} (hz : ζ ^ n = 1) (a b : ZMod n) :
    ζ ^ (a * b).val = (ζ ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, periodic_power hz, pow_mul]

theorem scaled_root {n : ℕ} [NeZero n] {ζ : ℂ} (hz : IsPrimitiveRoot ζ n)
    {u : ZMod n} (hu : IsUnit u) : IsPrimitiveRoot (ζ ^ u.val) n :=
  hz.pow_of_coprime _ ((invertible_iff u).mp hu)

theorem lag_recoding (w : Word) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 9)
    (s : Phase) {u : Time} (hu : IsUnit u) (r h : Time) :
    autocorrelation (recode w s u r) ξ h =
      autocorrelation w (ξ ^ s.val) (u * h) := by
  refine Fintype.sum_equiv (affine u r hu) _ _ ?_
  intro i
  change ξ ^ (s * w (u * (i + h) + r) - s * w (u * i + r)).val =
    (ξ ^ s.val) ^ (w (u * i + r + u * h) - w (u * i + r)).val
  rw [← mul_sub, rescale hξ.pow_eq_one, mul_add, add_right_comm]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
