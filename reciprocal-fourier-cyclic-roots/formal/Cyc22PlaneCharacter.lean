module

import Cyc22SevenGauss
public import Cyc22PlaneOrderedPaint

/-! Integral three-valued quadratic character, not a complex sign inferred from a field count. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Integer character to be read in characteristic zero on each ordered key. -/
@[expose] def tone (x : F) : ℤ :=
  if x = 0 then 0 else if x ^ 5 = 1 then 1 else -1

theorem tone_zero : tone 0 = 0 := by simp [tone]

theorem tone_one : tone 1 = 1 := by simp [tone]

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
  renaming fifth_sign → fifth_values

theorem tone_sign {x : F} (hx : x ≠ 0) : tone x = 1 ∨ tone x = -1 := by
  unfold tone
  rw [ite_eq_right hx]
  split <;> simp

theorem tone_plus {x : F} (hx : x ^ 5 = 1) : tone x = 1 := by
  have h : x ≠ 0 := by rintro rfl; simp at hx
  rw [tone, ite_eq_right h, ite_eq_left hx]

theorem tone_minus {x : F} (hx : x ^ 5 = -1) : tone x = -1 := by
  have h : x ≠ 0 := by rintro rfl; simp at hx
  rw [tone, ite_eq_right h, hx, ite_eq_right (by decide : (-1 : F) ≠ 1)]

theorem tone_mul (x y : F) : tone (x * y) = tone x * tone y := by
  by_cases a : x = 0
  · rw [a, zero_mul, tone_zero, zero_mul]
  by_cases b : y = 0
  · rw [b, mul_zero, tone_zero, mul_zero]
  rcases fifth_values _ a with h | h <;> rcases fifth_values _ b with k | k
  · rw [tone_plus h, tone_plus k, one_mul]
    exact tone_plus (by rw [mul_pow, h, k, mul_one])
  · rw [tone_plus h, tone_minus k, one_mul]
    exact tone_minus (by rw [mul_pow, h, k, one_mul])
  · rw [tone_minus h, tone_plus k, mul_one]
    exact tone_minus (by rw [mul_pow, h, k, mul_one])
  · rw [tone_minus h, tone_minus k, neg_mul_neg, one_mul]
    exact tone_plus (by rw [mul_pow, h, k, neg_mul_neg, one_mul])

theorem tone_neg (x : F) : tone (-x) = -tone x := by
  simpa only [tone_minus (by decide : (-1 : F) ^ 5 = -1), neg_one_mul]
    using tone_mul (-1) x

theorem tone_sum : ∑ x : F, tone x = 0 := by
  have h : (∑ x : F, -tone x) = ∑ x : F, tone x := by
    apply Finset.sum_bij (fun x _ => -x)
    · exact fun x _ => Finset.mem_univ _
    · intro x _ y _ hxy
      simpa only [neg_neg] using congrArg (fun a : F => -a) hxy
    · exact fun x _ => ⟨-x, Finset.mem_univ _, neg_neg x⟩
    · exact fun x _ => (tone_neg x).symm
  rw [Finset.sum_neg_distrib] at h
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
