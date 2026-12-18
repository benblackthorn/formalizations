module

public import ConductorDescent.Interval.LastHalf

/-!
# Bounding a nonidentity ratio by agreements

Mark both ends of each transition lying in the frequent
class. The two translates have equal mass, and the sum of
their masses covers the full row. For a fixed nonidentity
ratio, entering or leaving the frequent class gives a
specified small label at the other end.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {m : ℕ} {d e z : ℂ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}

theorem shift_count (A : G → ℂ) (t : G) (z : ℂ) :
    (∑ x, if A (x * t) ^ 143 = z then 1 else 0) = powerCount 143 z (rowBag A) := by
  rw [powerCount_row]
  exact Equiv.sum_comp (Equiv.mulRight t) (fun y => if A y ^ 143 = z then 1 else 0)

theorem div_ne (nz : z ≠ 0) (ne : z ≠ 1) (nd : d ≠ 0) : d / z ≠ d :=
  fun h => ne ((mul_eq_left₀ nd).mp ((div_eq_iff nz).mp h).symm)

theorem Half.ratio (h : Half A d m) (t : G) (nz : z ≠ 0) (ne : z ≠ 1) :
    powerCount 143 z (products t A) ≤ powerCount 143 1 (products t A) + 2 * m := by
  have nd := letter_ne_zero (by decide) h.valid
  have entering : z * d ≠ d := mt (mul_eq_right₀ nd).mp ne
  have leaving := div_ne nz ne nd
  have point (x : G) :
      (if (A x * star (A (x * t))) ^ 143 = z then 1 else 0) +
        (if A x ^ 143 = d then 1 else 0) + (if A (x * t) ^ 143 = d then 1 else 0) ≤
      1 + (if (A x * star (A (x * t))) ^ 143 = 1 then 1 else 0) +
        (if A x ^ 143 = z * d then 1 else 0) +
        (if A (x * t) ^ 143 = d / z then 1 else 0) := by
    simp only [power_eq_one h.row, power_eq h.row]
    by_cases a : A x ^ 143 = d <;> by_cases b : A (x * t) ^ 143 = d
    · simp [a, b, Ne.symm entering]
    · have iff : d = z * A (x * t) ^ 143 ↔ A (x * t) ^ 143 = d / z := by
        rw [eq_div_iff nz, mul_comm, eq_comm]
      simp only [a, b, iff, ite_true, ite_false]
      omega
    · simp only [a, b, ite_true, ite_false]
      omega
    simp only [a, b, ite_false]
    split <;> omega
  have sum := sum_le_sum (s := univ) (fun x _ => point x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, shift_count,
    ← powerCount_row] at sum
  have := h.large
  have := h.small _ entering
  have := h.small _ leaving
  unfold products
  omega

theorem ratio (l : Half A d m) (r : Half B e m) (t : G) (nz : z ≠ 0) (ne : z ≠ 1) :
    hits A B t z ≤ hits A B t 1 + 4 * m := by
  have := l.ratio t nz ne
  have := r.ratio t nz ne
  unfold hits
  omega

end ConductorDescent.Interval.Last
