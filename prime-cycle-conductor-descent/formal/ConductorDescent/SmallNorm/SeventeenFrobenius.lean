module

public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# A word on seventeen sites in characteristic five

The eighth iterate of Frobenius inverts the elements of a group of
order seventeen. No nonzero word over the field of five elements
is orthogonal to every translate. Apply this to the difference
between a word and one of its translates.
-/

public section

namespace ConductorDescent.SmallNorm

open Finset MonoidAlgebra

universe u

private theorem orthogonal_zero {G : Type u} [CommGroup G] [Fintype G]
    (size : Fintype.card G = 17) (f : G → ZMod 5)
    (ortho : ∀ t, ∑ x, f x * f (x * t) = 0) : ∀ x, f x = 0 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : CharP (MonoidAlgebra (ZMod 5) G) 5 := ⟨fun n => by
    rw [MonoidAlgebra.natCast_def, single_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  let F : MonoidAlgebra (ZMod 5) G := ∑ x, single x (f x)
  have coeff (x : G) : F.coeff x = f x := by
    simp [F, coeff_sum, Finsupp.single_apply]
  have inverse (x : G) : x ^ (5 ^ 8) = x⁻¹ := by
    have order : x ^ 17 = 1 := size ▸ pow_card_eq_one
    rw [pow_eq_pow_mod _ order, show 5 ^ 8 % 17 = 16 by decide]
    exact (inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact order)).symm
  have digit (a : ZMod 5) (n : ℕ) : a ^ (5 ^ n) = a := by
    induction n with
    | zero => rw [pow_zero, pow_one]
    | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  have raise (n : ℕ) : F ^ (5 ^ n) = ∑ x, single (x ^ (5 ^ n)) (f x) := by
    rw [← iterateFrobenius_def, show F = ∑ x, single x (f x) from rfl, map_sum]
    simp only [iterateFrobenius_def, single_pow, digit]
  have zero : F ^ (5 ^ 8 + 1) = 0 := by
    rw [pow_succ, raise, sum_mul]
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro y
    rw [coeff_sum, sum_apply]
    simp only [inverse, coeff_single_mul_apply, inv_inv, coeff, ortho, coeff_zero,
      zero_apply]
  have twice := pow_eq_zero_of_le (show 5 ^ 8 + 1 ≤ 5 ^ 8 * 5 ^ 8 by decide) zero
  rw [← pow_add, raise] at twice
  simp only [pow_add, pow_mul, inverse, inv_inv] at twice
  change F = 0 at twice
  intro x
  rw [← coeff x, twice, coeff_zero, zero_apply]

variable {G : Type u} [Group G] [Fintype G]

private theorem inner_constant (f : G → ZMod 5)
    (zero : ∀ t, ∑ x, (f x - f (x * t)) ^ 2 = 0) (t : G) :
    ∑ x, f x * f (x * t) = ∑ x, f x ^ 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have move : ∑ x, f (x * t) ^ 2 = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.mulRight t) (fun x => f x ^ 2)
  have h := zero t
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, move] at h
  apply mul_left_cancel₀ (by decide : (2 : ZMod 5) ≠ 0)
  linear_combination -h

/-- Vanishing quadratic differences at every shift force a constant word. -/
theorem constant_seventeen (size : Fintype.card G = 17) (f : G → ZMod 5)
    (zero : ∀ t, ∑ x, (f x - f (x * t)) ^ 2 = 0) : ∀ x y, f x = f y := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : IsCyclic G := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans size)
  let : CommGroup G := IsCyclic.commGroup
  have shifted (s t : G) : ∑ x, f (x * s) * f (x * t) = ∑ x, f x ^ 2 := by
    have h := Equiv.sum_comp (Equiv.mulRight s) (fun x => f x * f (x * (s⁻¹ * t)))
    simp only [Equiv.coe_mulRight, ← mul_assoc, mul_inv_cancel_right] at h
    exact h.trans (by simpa only [mul_assoc] using inner_constant f zero (s⁻¹ * t))
  have vanish (s t : G) :
      ∑ x, (f x - f (x * s)) * (f (x * t) - f (x * t * s)) = 0 := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, mul_assoc, shifted, inner_constant f zero]
    ring
  intro x y
  have h := orthogonal_zero size (fun i => f i - f (i * (x⁻¹ * y))) (vanish _) x
  exact sub_eq_zero.mp (by simpa using h)

end ConductorDescent.SmallNorm
