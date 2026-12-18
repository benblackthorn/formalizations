module

public import ConductorDescent.Interval.NineCubes

/-!
# A positive square for the order-nine overlaps

Translate a row successively by powers of the lag. The
combination with coefficients 1, −2, 2, −2, 2, −1 gives
a useful integral inequality after expanding the square.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Finset

variable {H : Type v} [Group H] [Fintype H]

private def shifted (f : H → ℕ) (t : H) (i : ℕ) (x : H) : ℤ := f (x*t^i)

private theorem ordered (f : H → ℕ) (t : H) {i j : ℕ} (h : i ≤ j) :
    (∑ x, shifted f t i x * shifted f t j x) = (dot f (t^(j-i)) : ℤ) := by
  conv_rhs => rw [dot,Nat.cast_sum,← Equiv.sum_comp (Equiv.mulRight (t^i))]
  simp only [shifted,Equiv.coe_mulRight,mul_assoc,← pow_add,Nat.add_sub_of_le h,Nat.cast_mul]

private theorem product (f : H → ℕ) (t : H) (i j : ℕ) :
    (∑ x, shifted f t i x * shifted f t j x) =
      (dot f (t^(j-i+(i-j))) : ℤ) := by
  rcases le_total i j with h | h
  · rw [ordered f t h, Nat.sub_eq_zero_of_le h, add_zero]
  rw [sum_congr rfl (fun x _ => mul_comm (shifted f t i x) _),
    ordered f t h,Nat.sub_eq_zero_of_le h,zero_add]

private theorem positive (f : H → ℕ) (t : H) :
    (0 : ℤ) ≤ 18 * dot f 1 - 32 * dot f t + 24 * dot f (t^2) -
      16 * dot f (t^3) + 8 * dot f (t^4) - 2 * dot f (t^5) := by
  let v := shifted f t
  have h : (0 : ℤ) ≤ ∑ x,
      (v 0 x - 2*v 1 x + 2*v 2 x - 2*v 3 x + 2*v 4 x - v 5 x)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  unfold v at h
  simp only [sq,add_mul,sub_mul,mul_add,mul_sub,mul_assoc,mul_left_comm _ (2 : ℤ),
    sum_add_distrib,sum_sub_distrib,← mul_sum,product,Nat.reduceSub,Nat.reduceAdd,
    pow_zero,pow_one] at h
  rw [sq]
  linarith only [h]

theorem reverse (n : Fintype.card H = 9) (f : H → ℕ) (t : H)
    {i j : ℕ} (h : i+j = 9) : dot f (t^i) = dot f (t^j) := by
  have e : t^i = (t^j)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_add,h,ninth n])
  rw [e,dot_inv]

theorem positive_pair (n : Fintype.card H = 9) (f g : H → ℕ) (t : H) :
    (0 : ℤ) ≤ 18 * ((dot f 1 : ℤ) + dot g 1) - 32 * (dot f t + (dot g t : ℤ)) +
      24 * (dot f (t^2) + (dot g (t^2) : ℤ)) -
      16 * (dot f (t^3) + (dot g (t^3) : ℤ)) +
      6 * (dot f (t^4) + (dot g (t^4) : ℤ)) := by
  have a := positive f t
  have b := positive g t
  rw [reverse n f t (show 5+4 = 9 by decide)] at a
  rw [reverse n g t (show 5+4 = 9 by decide)] at b
  linarith only [a,b]

end ConductorDescent.Interval.Nine
