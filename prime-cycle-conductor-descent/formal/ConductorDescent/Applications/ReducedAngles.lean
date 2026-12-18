module

public import ConductorDescent.Applications.Tilting
import Mathlib.Data.Int.GCD

/-!
# Specializing a moving family using a Bézout relation

If the simultaneous approximation uses power `d` and the original
alphabet has order `m`, a Bézout relation gives one parameter where
the new letters have orders dividing the label exponent times the gcd.
-/

public section

namespace ConductorDescent

private theorem gcd_power {w : ℂ} (hw : w ≠ 0) {m : ℕ} (hm : w ^ m = 1) (d : ℕ) :
    w ^ d.gcd m = (w ^ d) ^ d.gcdA m := by
  rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add₀ hw, zpow_mul, zpow_mul,
    zpow_natCast, zpow_natCast, hm, one_zpow, mul_one]

/-- The same parameter works for each unit letter `z` with `z ^ m = 1` and `z ^ L ∈ S`. -/
theorem specialize_angle {S : Finset ℂ} {h : ℂ → ℝ} {d : ℕ}
    (ha : ∀ z ∈ S, ‖z‖ = 1 → turn (h z) = z ^ d) (hd : 0 < d)
    (m : ℕ) {L : ℕ} (hL : 0 < L) :
    ∃ t : ℝ, ∀ z : ℂ, ‖z‖ = 1 → z ^ m = 1 → z ^ L ∈ S →
      tilt L h t z ^ (L * d.gcd m) = 1 := by
  let q := L * d.gcd m
  let a := d.gcdA m
  have hq : (q : ℝ) ≠ 0 := by
    have hn : 0 < q := Nat.mul_pos hL (Nat.gcd_pos_of_pos_left m hd)
    exact_mod_cast hn.ne'
  let t := -(a : ℝ) / q
  have ht (u : ℝ) : (q : ℝ) * (t * u) = ((-a : ℤ) : ℝ) * u := by
    rw [← mul_assoc, Int.cast_neg, show (q : ℝ) * t = -(a : ℝ) from mul_div_cancel₀ _ hq]
  refine ⟨t, fun z hn hm hz => ?_⟩
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hpow : (z ^ L) ^ m = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hm, one_pow]
  have hg : z ^ q = ((z ^ L) ^ d) ^ a := by
    rw [show q = L * d.gcd m from rfl, pow_mul]
    exact gcd_power (pow_ne_zero _ hne) hpow d
  change (z * turn (t * h (z ^ L))) ^ q = 1
  rw [mul_pow, turn_pow, ht, ← turn_zpow, ha _ hz (by rw [norm_pow, hn, one_pow]),
    zpow_neg, ← hg, mul_inv_cancel₀ (pow_ne_zero _ hne)]

end ConductorDescent
