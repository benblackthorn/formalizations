module

public import ConductorDescent.Interval.Small.Halves
import Mathlib.Tactic.Ring

/-!
# The signed distribution of the products in a pair of rows
-/

public section

namespace ConductorDescent.Interval.Small.Signs

open Boundary Finset Labels
open scoped Classical

universe u

variable {k j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ} {χ : G → ℤ} {z w : ℂ}

/-- Total weight of a class of products, before the two corrections. -/
@[expose]
noncomputable def products (χ : G → ℤ) (A : G → ℂ) (m : ℕ) (z : ℂ) : ℤ :=
  ∑ x, ∑ y, if (A x * star (A y)) ^ m = z then χ x * χ y else 0

private noncomputable def test (z w : ℂ) : ℤ :=
  (if w ^ 5 = z ^ 5 then 1 else 0) - 5 * (if w = z then 1 else 0)

private theorem vanish {I : Type u} [Fintype I] {a : I → ℂ}
    (cycles : SplitsIntoCycles j 5 a) (z : ℂ) : ∑ i, test z (a i) = 0 := by
  have eq := congrArg (Nat.cast : ℕ → ℤ) (full_bin (by decide) cycles z)
  rw [card_filter, card_filter] at eq
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Nat.cast_mul, Nat.cast_ofNat] at eq
  simp only [test, sum_sub_distrib, ← mul_sum, eq, sub_self]

variable [Group G]

private theorem regroup (h : Balanced χ) (A : G → ℂ) (z : ℂ) :
    products χ A 5 (z ^ 5) - 5 * products χ A 1 z =
    ∑ t, χ t * ∑ x, test z (A x * star (A (x * t))) := by
  simp only [products, mul_sum, ← sum_sub_distrib]
  rw [sum_comm (f := fun t x => χ t * test z (A x * star (A (x * t))))]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft x)]
  refine sum_congr rfl fun t _ => ?_
  simp only [Equiv.coe_mulLeft, h.mul, pow_one, test, mul_sub, mul_ite, mul_one, mul_zero]
  split_ifs <;> ring

private theorem lag (n : Fintype.card G = 14) (hk : k ≠ 0)
    (l : IsRow k A) (r : IsRow k B)
    (cycles : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 5 (correctedList A B t)) (z : ℂ) (t : G) :
    (∑ x, test z (A x * star (A (x * t)))) + (∑ x, test z (B x * star (B (x * t)))) =
      (if t = 1 then 30 * test z 1 else 0) - 2 * test z 1 := by
  by_cases e : t = 1
  · subst t
    simp only [mul_one, star_eq_inv hk (l _), star_eq_inv hk (r _),
      mul_inv_cancel₀ (letter_ne_zero hk (l _)), mul_inv_cancel₀ (letter_ne_zero hk (r _)),
      sum_const, card_univ, n, nsmul_eq_mul, ite_true]
    ring
  have w := vanish (cycles t e) z
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at w
  change test z 1 + (∑ x, test z (A x * star (A (x * t)))) +
    (test z 1 + ∑ x, test z (B x * star (B (x * t)))) = 0 at w
  rw [ite_eq_right e]
  omega

theorem identity (h : Balanced χ) (n : Fintype.card G = 14) (hk : k ≠ 0)
    (l : IsRow k A) (r : IsRow k B)
    (cycles : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 5 (correctedList A B t)) (z : ℂ) :
    products χ A 5 (z ^ 5) + products χ B 5 (z ^ 5) =
      5 * (products χ A 1 z + products χ B 1 z) +
        30 * ((if 1 = z ^ 5 then 1 else 0) - 5 * (if 1 = z then 1 else 0)) := by
  have both := congrArg₂ (· + ·) (regroup h A z) (regroup h B z)
  rw [← sum_add_distrib] at both
  simp only [← mul_add, lag n hk l r cycles, mul_sub, mul_ite, mul_zero, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true, h.one, one_mul, ← sum_mul, h.total, zero_mul,
    sub_zero] at both
  unfold test at both
  rw [one_pow] at both
  omega

end ConductorDescent.Interval.Small.Signs
