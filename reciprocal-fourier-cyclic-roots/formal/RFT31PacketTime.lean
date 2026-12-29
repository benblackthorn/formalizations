module

public import RFT31PacketValue
public import RFT31CircleStagger
public import RFT31CircleOffset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

open CongruenceTorus CongruenceTorus.Indexed

variable {u t : ℂ} {p h : ℕ}

/-- Chart with decoded starting letters and nonnegative heights. -/
noncomputable abbrev raised (p : ℕ) (u : ℂ) : Chart 26 :=
  ⟨start p u, fun j => liftHeight p j.val⟩

theorem bounds (p : ℕ) : interval (height p) (-1) 2 := by
  intro j
  have := lift_lt p j.val
  unfold height
  omega

theorem same_chart (p : ℕ) (u : ℂ) :
    centered (start p u) (height p) (-1) = raised p u := by
  simp only [centered, raised, height, sub_neg_eq_add, sub_add_cancel, Int.toNat_natCast]

theorem unshift (p : ℕ) (u : ℂ) (ht : t ≠ 0) :
    lag (shore p u t) = lag (atPhase (raised p u) t) := by
  have hh := read_lag (c := start p u) (bounds p) ht
  rw [same_chart] at hh
  exact hh

theorem cubic_ratio (hu : IsPrimitiveRoot u 3) (a b : ℕ) (hb : b < 3) :
    u ^ ((a+3-b)%3) = u^a / u^b := by
  rw [periodic hu.pow_eq_one]
  apply (eq_div_iff (pow_ne_zero b (hu.ne_zero (by decide)))).mpr
  rw [← pow_add, Nat.sub_add_cancel (by omega : b ≤ a+3), pow_add, hu.pow_eq_one, mul_one]

theorem bin_value (hu : IsPrimitiveRoot u 3) (ht : t ≠ 0) (p : ℕ) (k j : ZMod 26) :
    term u t (bin p k.val j.val) =
    t^2 * (atPhase (raised p u) t (j+k) / atPhase (raised p u) t j) := by
  let a := liftHeight p (j+k).val + 2 - liftHeight p j.val
  let b := (tone p (j+k).val + 3 - tone p j.val) % 3
  have hh : bin p k.val j.val = 3*a + b := by
    unfold a b bin
    rw [ZMod.val_add]
  have hb : b < 3 := Nat.mod_lt _ (by decide)
  rw [hh, term, show (3*a+b)/3 = a by omega, show (3*a+b)%3 = b by omega]
  have he : liftHeight p j.val ≤ 2 := by have := lift_lt p j.val; omega
  change t^a * u^b = t^2 * ((u ^ tone p (j+k).val * t ^ liftHeight p (j+k).val) /
    (u ^ tone p j.val * t ^ liftHeight p j.val))
  rw [shift_exponent _ _ he ht]
  unfold b
  rw [cubic_ratio hu _ _ (tone_lt _ _)]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
