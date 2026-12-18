module

public import ConductorDescent.Interval.TriangleSupport
import ConductorDescent.Interval.Alphabet
import ConductorDescent.Interval.PrimeCounts
import ConductorDescent.Interval.Parameters

/-!
# A character test for the seventh-root coordinate

On the 105th roots, the forty-fifth power keeps only order seven
and the seventh power kills it. For a vanishing sum of these roots
the six nonconstant seventh-root characters give equal weighted sums
above each of the seven values.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {I : Type*} [Fintype I] {R : I → ℂ}

private theorem moment (row : IsRow 105 R) (van : rowSum R = 0)
    (a : ℂ) (j : Fin 6) :
    ∑ i, R i ^ 7 * (R i ^ 45 / a) ^ (j.val + 1) = 0 := by
  have units : ∀ i : Fin 6, Nat.Coprime (7 + 45 * (i.val + 1)) 105 := by decide
  have zero : ∑ i, R i ^ (7 + 45 * (j.val + 1)) = 0 := by
    simpa using sum_pow (by decide : 0 < 105) (units j) row (s := 0) (by simpa using van)
  simp only [div_pow, ← mul_div_assoc, ← pow_mul, ← pow_add]
  simp only [div_eq_mul_inv, ← sum_mul, zero, zero_mul]

omit [Fintype I] in
private theorem character (row : IsRow 105 R) {a : ℂ} (ha : a ∈ roots 7) (i : I) :
    (∑ j : Fin 6, (R i ^ 45 / a) ^ (j.val + 1)) =
      (if R i ^ 45 = a then (7 : ℂ) else 0) - 1 := by
  have h : R i ^ 45 ∈ roots 7 := by
    change (R i ^ 45) ^ 7 = 1
    rw [← pow_mul, show 45 * 7 = 105 * 3 by decide, pow_mul, row, one_pow]
  have hs := letter_sum (root_div h ha)
  rw [show 7 = 6 + 1 by rfl, sum_range_succ', pow_zero] at hs
  simp only [div_eq_one_iff_eq (letter_ne_zero (by decide : 7 ≠ 0) ha)] at hs
  exact (Fin.sum_univ_eq_sum_range (fun j => (R i ^ 45 / a) ^ (j + 1)) 6).trans
    (by simpa [show (6 : ℂ) + 1 = 7 by norm_num] using eq_sub_of_add_eq hs)

/-- Seven times the weighted sum over one value equals the whole sum. -/
theorem seventh_weight (row : IsRow 105 R) (van : rowSum R = 0)
    {a : ℂ} (ha : a ∈ roots 7) :
    7 * (∑ i, if R i ^ 45 = a then R i ^ 7 else 0) = ∑ i, R i ^ 7 := by
  have eq : ∑ i, R i ^ 7 * (∑ j : Fin 6, (R i ^ 45 / a) ^ (j.val + 1)) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => moment row van a j
  simp only [character row ha, mul_sub, mul_ite, mul_zero, mul_one, sum_sub_distrib] at eq
  rw [← sub_eq_zero.mp eq, mul_sum]
  exact sum_congr rfl fun i _ => by split <;> simp [mul_comm]

end ConductorDescent.Interval.Triangles
