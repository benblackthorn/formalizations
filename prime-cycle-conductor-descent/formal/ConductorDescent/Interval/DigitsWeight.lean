module

public import ConductorDescent.Interval.DigitsCount

/-!
# The two congruences for reduced labels

Counting colours gives divisibility by seven. Summing the original
exponents, each cycle contributes seven times its grade modulo
forty-nine.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {I : Type u} [Fintype I] {e : I → Fin 49} {m : Fin 7 → ℕ}

theorem Uniform.sums (h : Uniform e m) (f : Fin 49 → ℕ) :
    (∑ x, f (e x)) = ∑ d, m d * ∑ c, f (join d c) := by
  have sum : (∑ x, f (e x)) = ∑ j, count e j * f j := by
    simp only [count, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun j x => if e x = j then f j else 0)]
    simp
  rw [sum, ← digits.sum_comp, Fintype.sum_prod_type]
  unfold Uniform at h
  simp only [h, show ∀ d c, digits (d, c) = join d c from fun _ _ => rfl, grade_join,
    mul_sum]

theorem Uniform.labels (h : Uniform e m) (d : Fin 7) :
    (∑ x, if grade (e x) = d then 1 else 0 : ℕ) = m d * 7 := by
  rw [h.sums (fun j => if grade j = d then 1 else 0)]
  simp [grade_join, mul_ite]

private theorem sum_colour (d : Fin 7) :
    (∑ c, (join d c).val) = 7 * d.val + 49 * 3 := by
  have s : (∑ c : Fin 7, c.val) = 21 := by decide
  simp only [join, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← mul_sum, s]
  rfl

theorem Uniform.weights (h : Uniform e m) :
    (∑ x, (e x).val) ≡ (∑ x, (grade (e x)).val) [MOD 49] := by
  rw [h.sums Fin.val, h.sums (fun j => (grade j).val)]
  simp only [sum_colour, grade_join, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have step (d : Fin 7) : m d * (7 * d.val + 49 * 3) =
      m d * (7 * d.val) + 49 * (m d * 3) := by ring
  simp only [step, sum_add_distrib, ← mul_sum]
  exact Nat.modEq_of_dvd (by simp)

end ConductorDescent.Interval.Digits
