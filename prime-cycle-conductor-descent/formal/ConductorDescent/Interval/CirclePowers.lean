module

public import ConductorDescent.Boundary.Roots

/-!
# Small exponents in a circle description

Let p ≥ 11 be the least prime divisor of k. For a parameter in μₖ outside μₚ,
its pth power has order at least p, so the exponents −1, 0 and 1 give distinct values.
-/

public section

namespace ConductorDescent.Interval

open Boundary

variable {k p : ℕ} {z w : ℂ} {m n : ℤ}

/-- A character of order dividing k and greater than one distinguishes
two integer exponents differing by less than the least prime of k. -/
theorem short_powers (hk : 1 < k) (least : p = k.minFac) (hz : z ∈ roots k) (ne : z ≠ 1)
    (small : (m - n).natAbs < p) (eq : z ^ m = z ^ n) : m = n := by
  have nz := letter_ne_zero hk.ne_zero hz
  have rel : z ^ (m - n) = 1 := by
    rw [zpow_sub₀ nz, eq, div_self (zpow_ne_zero _ nz)]
  have pos : z ^ (m - n).natAbs = 1 := by
    rw [← zpow_natCast]
    rcases Int.natAbs_eq (m - n) with h | h
    · rwa [← h]
    · rw [h, zpow_neg, inv_eq_one] at rel
      exact rel
  by_contra diff
  have cop := Nat.coprime_of_lt_minFac (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr diff))
    (least ▸ small)
  exact ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one hz) (orderOf_dvd_of_pow_eq_one pos)))

theorem read_exponent {G : Type*} {A B : G → ℂ} {u v : G → ℤ}
    (ha : IsRow p A) (hb : IsRow p B)
    (eq : ∀ x, A x * z ^ u x = B x * w ^ v x) :
    ∀ x, (z ^ p) ^ u x = (w ^ p) ^ v x := by
  intro x
  have h := congrArg (· ^ p) (eq x)
  rw [mul_pow, mul_pow, ha, hb, one_mul, one_mul, ← zpow_natCast, ← zpow_natCast (w ^ v x),
    zpow_comm, zpow_comm w, zpow_natCast, zpow_natCast] at h
  exact h

end ConductorDescent.Interval
