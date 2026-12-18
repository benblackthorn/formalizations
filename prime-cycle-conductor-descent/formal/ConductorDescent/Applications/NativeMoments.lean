module

public import ConductorDescent.Applications.NativeRows
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# First and second moments of complementary rows

Reversing the lag of the second row changes the sign in
the first moment. The target contributes zero since both
positive powers used here sum to zero in the time field.
-/

public section

namespace ConductorDescent.Nineteen

variable {u v : Word}

theorem positions_sum : ∑ i : ZMod 19, i = 0 := by decide +kernel

theorem squares_sum : ∑ i : ZMod 19, i ^ 2 = 0 := by decide +kernel

private theorem distribution (h : Paired u v) (d : ZMod 5)
    (r : ℕ) (hr : r ≠ 0) (hs : ∑ i : ZMod 19, i ^ r = 0) :
    moment u r d + (∑ t : ZMod 19, t ^ r * (hist v (-t) d : ZMod 19)) = 0 := by
  let k : ℕ := 8 - if d = 0 then 2 else 0
  have he (t : ZMod 19) :
      t ^ r * (hist u t d : ZMod 19) + t ^ r * (hist v (-t) d : ZMod 19) =
      t ^ r * k := by
    by_cases ht : t = 0
    · rw [ht, zero_pow hr, zero_mul, zero_mul, zero_mul, add_zero]
    rw [← mul_add, ← Nat.cast_add, show hist u t d + hist v (-t) d = k from
      Nat.eq_sub_of_add_eq (h t ht d)]
  rw [moment, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun t _ => he t),
    ← Finset.sum_mul, hs, zero_mul]

theorem Paired.linear (h : Paired u v) (d : ZMod 5) : moment u 1 d = moment v 1 d := by
  have hs := distribution h d 1 one_ne_zero (by simpa using positions_sum)
  rw [← Equiv.sum_comp (Equiv.neg (ZMod 19))
    (fun t => t ^ 1 * (hist v (-t) d : ZMod 19))] at hs
  change moment u 1 d + (∑ t : ZMod 19, (-t) ^ 1 * (hist v (- -t) d : ZMod 19)) = 0 at hs
  rw [← sub_eq_zero, sub_eq_add_neg]
  simpa only [moment, neg_neg, pow_one, neg_mul, Finset.sum_neg_distrib] using hs

theorem Paired.quadratic (h : Paired u v) (d : ZMod 5) :
    moment u 2 d = -moment v 2 d := by
  have hs := distribution h d 2 (by decide) squares_sum
  rw [← Equiv.sum_comp (Equiv.neg (ZMod 19))
    (fun t => t ^ 2 * (hist v (-t) d : ZMod 19))] at hs
  change moment u 2 d + (∑ t : ZMod 19, (-t) ^ 2 * (hist v (- -t) d : ZMod 19)) = 0 at hs
  rw [← add_eq_zero_iff_eq_neg]
  simpa only [moment, neg_neg, neg_sq] using hs

end ConductorDescent.Nineteen
