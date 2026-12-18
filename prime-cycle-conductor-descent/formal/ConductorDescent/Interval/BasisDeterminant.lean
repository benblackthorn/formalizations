module

public import ConductorDescent.Interval.BasisHadamard

/-!
# The determinant threshold

A two-coordinate frame and every three-coordinate frame retaining
one free row have determinant at most ten in absolute value.
Only a full three-coordinate frame can obstruct the lift.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem Frame.bounded {M : Matrix I I ℤ} {F : Finset I} {x : I → Label k}
    {a : Place → Row I} (h : Frame (Comparison a x) M F)
    (small : ∀ i, weight (a i) ≤ 1) (lo : 7 ≤ k.minFac)
    (nz : ∀ i, x i ≠ 0) (i : I) : sizeSq (M i) ≤ 10 := by
  by_cases hi : i ∈ F
  · rw [h.free _ hi, unit_size]
    decide
  have c := h.fixed i hi
  exact short_size _ (c.short small) (c.bounded small lo nz)

private theorem bound {d : ℤ} {m : ℕ} (h : d ^ 2 < ((m : ℤ) + 1) ^ 2) :
    d.natAbs ≤ m := by
  by_contra! hi
  have inc : (m : ℤ) + 1 ≤ d.natAbs := by omega
  rw [← Int.natAbs_sq] at h
  exact h.not_ge (pow_le_pow_left₀ (by omega) inc _)

theorem square {M : Matrix (Fin 2) (Fin 2) ℤ} (h : ∀ i, sizeSq (M i) ≤ 10) :
    M.det.natAbs ≤ 10 :=
  bound ((area M).trans_lt ((mul_le_mul (h 0) (h 1) (nonnegative _) (by decide)).trans_lt
    (by decide)))

variable {M : Matrix (Fin 3) (Fin 3) ℤ}

theorem cube (h : ∀ i, sizeSq (M i) ≤ 10) : M.det.natAbs ≤ 31 := by
  have two := mul_le_mul (h 0) (h 1) (nonnegative _) (by decide)
  have all := mul_le_mul two (h 2) (nonnegative _) (by decide)
  exact bound ((volume M).trans_lt (all.trans_lt (by decide)))

theorem flat (h : ∀ i, sizeSq (M i) ≤ 10) {i : Fin 3} (one : sizeSq (M i) = 1) :
    M.det.natAbs ≤ 10 := by
  have t := volume M
  apply bound
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
  · rw [one, one_mul] at t
    exact t.trans_lt ((mul_le_mul (h 1) (h 2) (nonnegative _) (by decide)).trans_lt (by decide))
  · rw [one, mul_one] at t
    exact t.trans_lt ((mul_le_mul (h 0) (h 2) (nonnegative _) (by decide)).trans_lt (by decide))
  rw [one, mul_one] at t
  exact t.trans_lt ((mul_le_mul (h 0) (h 1) (nonnegative _) (by decide)).trans_lt (by decide))

end ConductorDescent.Interval.Basis
