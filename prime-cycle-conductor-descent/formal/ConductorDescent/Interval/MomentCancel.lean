module

public import ConductorDescent.Interval.MomentTime

/-!
# The zero colour component and the pooled lag law

Adding the missing mark to each row kills its total
colour transform. Away from the identity quotient lag
the pooled colour transform of a column is zero, since
the correction is eighteen.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

variable {A B : Grid} {D E : Strip} {p : Shape} {m : Fin 7 → ℕ}

theorem total (a : Frame 9 m A D) (i : Fin 7) :
    (∑ y, colour A i y) = if i = 0 then -1 else 0 := by
  have full (c : Fin 7) : (∑ y, (A y (join i c) : K)) +
      (if i = 0 ∧ c = 0 then 1 else 0) = (m i : K) := by
    have h := congrArg (Nat.cast : ℕ → K) (a.full (join i c))
    have eq : join i c = 0 ↔ i = 0 ∧ c = 0 :=
      (by decide : ∀ i c, join i c = 0 ↔ i = 0 ∧ c = 0) i c
    simpa only [Nat.cast_add, Nat.cast_sum, eq, grade_join, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero] using h
  have add := sum_congr (s₁ := univ) rfl fun c _ => congrArg (chi c * ·) (full c)
  simp only [mul_add, mul_sum, sum_add_distrib, ← sum_mul, chi_sum, zero_mul] at add
  rw [show (∑ c, chi c * (if i = 0 ∧ c = 0 then (1 : K) else 0)) =
      if i = 0 then 1 else 0 by
        by_cases h : i = 0 <;> simp [h, chi_zero]] at add
  rw [show (∑ y, colour A i y) = ∑ c, ∑ y, chi c * (A y (join i c) : K)
    from sum_comm, eq_neg_of_add_eq_zero_left add]
  split <;> simp

theorem cancel (h : Diagram A B D E p) (d : Fin 7) {y : Nine.Three} (ne : y ≠ 1) :
    column A y d + column B y d = 0 := by
  obtain ⟨v, full, _⟩ := h.projected
  have eq (c : Fin 7) :
      (mass A y (join d c) : K) + mass B y (join d c) = (v y d : K) := by
    have a := congrArg (Nat.cast : ℕ → K) (full y (join d c))
    have z : (↑(2 * 9 : ℕ) : K) = 0 := by decide +kernel
    simp only [grade_join, ne, false_and, ite_false, add_zero, Nat.cast_add,
      Nat.cast_ite, z, Nat.cast_zero, ite_self] at a
    exact a
  simp only [column, ← sum_add_distrib, ← mul_add, eq, ← sum_mul, chi_sum, zero_mul]

theorem vanishes (h : Diagram A B D E p) (d : Fin 7) (w : Nine.Three → K) (z : w 1 = 0) :
    (∑ y, w y * column A y d) + (∑ y, w y * column B y d) = 0 := by
  rw [← sum_add_distrib]
  refine sum_eq_zero fun y _ => ?_
  rw [← mul_add]
  by_cases ne : y ≠ 1
  · rw [cancel h d ne, mul_zero]
  rw [not_not.mp ne, z, zero_mul]

end ConductorDescent.Interval.Moment
