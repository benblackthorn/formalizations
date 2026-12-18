module

public import ConductorDescent.Interval.Small.SeptetIntersections
import ConductorDescent.SmallNorm.PrimeChanges

/-!
# Doubling a shift on seven sites
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


variable {z : ℂ}

theorem at_most_three (n : Fintype.card G = 7) (ne : t ≠ 1)
    (three : powerCount m z (rowBag A) = 3) : overlap m A z t + overlap m A z (t ^ 2) ≤ 3 := by
  have order := (full_order (by rw [n]; decide) ne).trans n
  let f := fun i : Fin 7 => t ^ i.val
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun i j e => Fin.ext ?_, by rw [Fintype.card_fin,n]⟩
    have q := pow_eq_pow_iff_modEq.mp e
    rw [order] at q
    exact q.eq_of_lt_of_lt i.isLt j.isLt
  have back : t ^ 6 = t⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ, show 6 + 1 = 7 by decide, ← order, pow_orderOf_eq_one])
  have other : t ^ 5 = (t ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_add, show 5 + 2 = 7 by decide, ← order, pow_orderOf_eq_one])
  have diag : overlap m A z 1 = 3 := by
    simpa [overlap, powerCount_row] using three
  have total := overlap_sum m A z
  rw [three, ← Equiv.sum_comp (Equiv.ofBijective _ bij)] at total
  simp [f, Fin.sum_univ_succ, back, other, overlap_inv, diag] at total
  omega

theorem doubled (n : Fintype.card G = 7) (three : powerCount m z (rowBag A) = 3) (t : G) :
    2 * overlap m A z t ≤ 3 + overlap m A z (t ^ 2) ∧
    2 ≤ 2 * overlap m A z t + overlap m A z (t ^ 2) := by
  let f (x : G) := if A x ^ m = z then 1 else 0
  let w (t x : G) := if A x ^ m = z ∧ A (x * t) ^ m = z then 1 else 0
  have p (x : G) : w t x + w t (x * t) ≤ f (x * t) + w (t ^ 2) x ∧
      f x + f (x * t) + f (x * t * t) ≤ 1 + w t x + w t (x * t) + w (t ^ 2) x := by
    simp only [w, f, sq, mul_assoc]
    by_cases a : A x ^ m = z <;> by_cases b : A (x * t) ^ m = z <;>
      by_cases c : A (x * (t * t)) ^ m = z <;> simp [a,b,c]
  have first := sum_le_sum (s := univ) fun x _ => (p x).1
  have last := sum_le_sum (s := univ) fun x _ => (p x).2
  have s : (∑ x, f x) = 3 := (powerCount_row ..).symm.trans three
  have shift (g : G → ℕ) : (∑ x, g (x * t)) = ∑ x, g x := Equiv.sum_comp (Equiv.mulRight t) g
  simp only [sum_add_distrib, shift (fun x => f (x * t)), shift (w t), shift f, s, sum_const,
    card_univ, n, smul_eq_mul] at first last
  change 2 * (∑ x, w t x) ≤ 3 + (∑ x, w (t ^ 2) x) ∧
    2 ≤ 2 * (∑ x, w t x) + (∑ x, w (t ^ 2) x)
  omega

end ConductorDescent.Interval.Small.Septet
