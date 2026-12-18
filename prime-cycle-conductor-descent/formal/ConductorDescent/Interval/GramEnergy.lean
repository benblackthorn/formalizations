module

public import ConductorDescent.Interval.GramKernel
import Mathlib.Algebra.Order.Chebyshev

/-!
# Positivity from the two translated indicator arrays

Multiplying the quadratic form by p gives the sum of the two squared
column combinations plus a constant times the square of the total
coefficient. If p and the row sum R are positive, centering leaves
a positive multiple of that square.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

universe v

variable {I : Type u} [Fintype I] {G : Type v} [Group G] [Fintype G]

private theorem energy (κ : I → G) (S : Finset G) (x : V I) :
    ∑ a, combination κ S x a ^ 2 =
      ∑ i, ∑ j, x i * x j * (cuts S S ((κ i)⁻¹ * κ j) : ℤ) := by
  simp only [combination, sq, sum_mul, mul_sum, column_dot]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  ac_rfl

variable {p R : ℕ} {k : ℤ} {S T : Finset G} {f : G → ℤ}

private theorem total_energy
    (eq : ∀ t, (p : ℤ) * f t = k + (cuts S S t : ℤ) + cuts T T t)
    (κ : I → G) (x : V I) :
    (p : ℤ) * form κ f x x = k * (∑ i, x i) ^ 2 +
      (∑ a, combination κ S x a ^ 2) + ∑ a, combination κ T x a ^ 2 := by
  rw [energy, energy, form_apply, sq]
  simp only [sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm, eq]
  ring

theorem mass_identity
    (eq : ∀ t, (p : ℤ) * f t = k + (cuts S S t : ℤ) + cuts T T t)
    (row : ∑ t, f t = R) :
    (p : ℤ) * R = Fintype.card G * k + (S.card : ℤ) ^ 2 + (T.card : ℤ) ^ 2 := by
  rw [← row, mul_sum, sum_congr rfl (fun t _ => eq t)]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_sum,
    cuts_sum, Nat.cast_mul, sq]

private theorem lower (κ : I → G) (S : Finset G) (x : V I) :
    ((S.card : ℤ) ^ 2) * (∑ i, x i) ^ 2 ≤
      (Fintype.card G : ℤ) * ∑ a, combination κ S x a ^ 2 := by
  have bound := sq_sum_le_card_mul_sum_sq (s := univ) (f := combination κ S x)
  rw [column_sum, card_univ, mul_pow, mul_comm] at bound
  exact bound

theorem energy_bound
    (eq : ∀ t, (p : ℤ) * f t = k + (cuts S S t : ℤ) + cuts T T t)
    (row : ∑ t, f t = R) (κ : I → G) (x : V I) :
    (p : ℤ) * R * (∑ i, x i) ^ 2 ≤
      (Fintype.card G : ℤ) * ((p : ℤ) * form κ f x x) := by
  rw [mass_identity eq row, total_energy eq, add_mul, add_mul, mul_add, mul_add]
  apply add_le_add _ (lower κ T x)
  apply add_le_add _ (lower κ S x)
  exact le_of_eq (mul_assoc _ _ _)

theorem positive (hp : 0 < p)
    (eq : ∀ t, (p : ℤ) * f t = k + (cuts S S t : ℤ) + cuts T T t)
    (row : ∑ t, f t = R) (κ : I → G) (x : V I) : 0 ≤ form κ f x x := by
  have bound := energy_bound eq row κ x
  by_contra! neg
  have npos : (0 : ℤ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ppos : (0 : ℤ) < p := by exact_mod_cast hp
  have bad := mul_neg_of_pos_of_neg npos (mul_neg_of_pos_of_neg ppos neg)
  exact bad.not_ge ((mul_nonneg (mul_nonneg ppos.le (Int.natCast_nonneg _))
    (sq_nonneg _)).trans bound)

theorem vanishing_columns (hp : 0 < p) (hr : 0 < R)
    (eq : ∀ t, (p : ℤ) * f t = k + (cuts S S t : ℤ) + cuts T T t)
    (row : ∑ t, f t = R) (κ : I → G) (x : V I) (hx : form κ f x x = 0) :
    ∀ g, combination κ S x g = 0 := by
  have bound := energy_bound eq row κ x
  rw [hx, mul_zero, mul_zero] at bound
  have pos : 0 < (p : ℤ) * R := mul_pos (by omega) (by omega)
  have zero := (mul_nonneg pos.le (sq_nonneg _)).antisymm' bound
  have vanish := (mul_eq_zero.mp zero).resolve_left pos.ne'
  have total := total_energy eq κ x
  rw [vanish, hx, mul_zero, mul_zero, zero_add] at total
  have other : 0 ≤ ∑ a, combination κ T x a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  intro g
  have le := single_le_sum (f := fun a => combination κ S x a ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ g)
  have part : combination κ S x g ^ 2 = 0 := le_antisymm (by omega) (sq_nonneg _)
  exact sq_eq_zero_iff.mp part

end ConductorDescent.Interval.Gram
