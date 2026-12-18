module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-!
# Forbidden row sums for three or four slots

For a row sum twice p the smaller of the two degrees would have to
be one. At the other row sums the product of two degrees at least five
has to equal the group order. Only small factors remain.
-/

public section

namespace ConductorDescent.Interval.Gram

variable {a b n p : ℕ}

private theorem small_odd (cop : a.Coprime b) (even : 2 ∣ a + b) : ¬ 2 ∣ a := by
  intro ha
  have one := Nat.eq_one_of_dvd_coprimes cop ha ((Nat.dvd_add_right ha).mp even)
  omega

/-- The symmetric split p plus p cannot give a row sum twice p. -/
theorem no_twice (lo : 3 ≤ p) (size : n = 3 * p - 1 ∨ 5 ≤ p ∧ n = 4 * p - 1)
    (pos : 0 < a) (order : a ≤ b) (add : a + b = 2 * p)
    (cop : a.Coprime b) (dv : a * b ∣ n) : False := by
  have odd := small_odd cop (by omega)
  have le := Nat.le_of_dvd (by omega : 0 < n) dv
  have one : a = 1 := by
    by_contra ne
    have lower : 3 ≤ a := by omega
    have total : 3 * b + 3 * a ≤ a * b + 9 := by
      nlinarith [Nat.mul_le_mul_right (b - 3) lower,
        Nat.sub_add_cancel (show 3 ≤ b by omega)]
    omega
  subst a
  rw [one_mul] at dv
  rcases size with h | h
  · have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega) dv (by omega)
    omega
  have next : n = 2 * b + 1 := by omega
  rw [next] at dv
  have one := Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_left b 2)).mp dv)
  omega

private theorem small_factor (lo : 11 ≤ p) (size : n = 4 * p - 1)
    (small : a = 1 ∨ a = 3) (add : a + b = p + 1 ∨ a + b = p + 3)
    (dv : a * b ∣ n) : False := by
  obtain ⟨m, e⟩ := (dvd_mul_left b a).trans dv
  have low : 3 < m := by
    by_contra! bad
    have := Nat.mul_le_mul_left b bad
    omega
  have high : m < 5 := by
    by_contra! bad
    have := Nat.mul_le_mul_left b bad
    omega
  rw [show m = 4 by omega] at e
  omega

/-- The remaining asymmetric splits have row sums p plus one or three. -/
theorem no_near (lo : 11 ≤ p) (size : n = 4 * p - 1) (oddp : Odd p)
    (pos : 0 < a) (order : a ≤ b) (add : a + b = p + 1 ∨ a + b = p + 3)
    (cop : a.Coprime b) (dv : a * b ∣ n) : False := by
  obtain ⟨m, hm⟩ := oddp
  have ne : a ≠ b := by
    rintro rfl
    have one : a = 1 := by simpa [Nat.Coprime] using cop
    omega
  have odd := small_odd cop (by omega)
  by_cases low : a < 5
  · exact small_factor lo size (by omega) add dv
  have large : n < 2 * (a * b) := by
    have bound := Nat.mul_le_mul_right b (show 5 ≤ a by omega)
    omega
  have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega) dv large
  by_cases five : a = 5
  · subst a
    have fifteen : b = 15 := by omega
    subst b
    exact (by decide : ¬ Nat.Coprime 5 15) cop
  have big : 8 ≤ b := by omega
  have total : 7 * b + 8 * a ≤ a * b + 56 := by
    nlinarith [Nat.mul_le_mul_right (b - 8) (show 7 ≤ a by omega),
      Nat.sub_add_cancel big]
  omega

end ConductorDescent.Interval.Gram
