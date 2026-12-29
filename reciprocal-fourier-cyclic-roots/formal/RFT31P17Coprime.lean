module

public import RFT31P17Readback
public import RFT31P17Transport
public import RFT31P17Trace
import RFT31RigidMasks
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

open RigidTrace

/-- Rationality alone fixes the value, not the cardinality. -/
theorem rational_formula {m : ℕ} {ξ ω u : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (hω : IsPrimitiveRoot ω 26)
    (hu : IsPrimitiveRoot u m) (hm : 0 < m) (hd : ¬ 13 ∣ m)
    (S : Finset Time) (q : ℚ) (hq : (∑ k ∈ S, weight ξ ω u u⁻¹ k) = (q : ℂ)) :
    (q : ℂ) = 27 * (S.card : ℂ) - (if (0 : Time) ∈ S then 26 else 0) := by
  have hx : ξ ^ (6 * m) = 1 := by
    rw [pow_mul, show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hξ.pow_eq_one, one_pow, one_pow]
  have hv : u ^ (6 * m) = 1 := by
    rw [Nat.mul_comm 6 m, pow_mul, hu.pow_eq_one, one_pow]
  have hi : u⁻¹ ^ (6 * m) = 1 := by rw [inv_pow, hv, inv_one]
  let a := lag ξ u u⁻¹
  have he : weight ξ ω u u⁻¹ = transform a ω := funext (spectrum hω.pow_eq_one ξ u u⁻¹)
  rw [he] at hq
  have hs := third_scalar hξ
  have ht := hξ.pow_eq_one
  have hunit := mul_inv_cancel₀ (hu.ne_zero hm.ne')
  have hz : transform a ω 0 = 1 := by rw [← he]; exact zero_power hs ht hω.pow_eq_one _ _
  have ha : transform a ω 13 = 27 := by
    rw [← he]; exact half_power hs ht (half_root hω) _ _
  have hl := one_label hω a hz ha (lag_zero ht hunit) (lag_half hs ht hunit)
  apply mul_left_cancel₀ (show (12 : ℂ) ≠ 0 by norm_num)
  calc
    _ = ∑ _t ∈ units12, (q : ℂ) := by rw [Finset.sum_const, size12, nsmul_eq_mul]; norm_num
    _ = ∑ t ∈ units12, ∑ k ∈ S, transform a (ω ^ powerIndex t) k := by
      refine Finset.sum_congr rfl ?_
      intro t ht'
      obtain ⟨hn, hl'⟩ := Finset.mem_erase.mp ht'
      exact (fixed_sum hm hd hx hv hi hω.pow_eq_one S q hq (Finset.mem_range.mp hl') hn).symm
    _ = ∑ k ∈ S, 12 * (27 - (if k = 0 then (26 : ℂ) else 0)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hl k
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' S 0 (fun _ => (26 : ℂ)), mul_comm (S.card : ℂ)]

theorem coprime_signed (b : Bool) {m : ℕ} {ξ ω t : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (hω : IsPrimitiveRoot ω 26)
    (ht : IsPrimitiveRoot t m) (hm : 0 < m) (hd : ¬ 13 ∣ m) : passes (power b ξ ω t) := by
  rw [power_eq b hξ hω ht hm]
  intro S z hs
  apply extreme_card S z
  have hq : ((26 * (z : ℚ) : ℚ) : ℂ) = 26 * (z : ℂ) := by norm_num
  rw [← hq]
  exact rational_formula hξ hω (parameter_root ht b) hm hd S _ (hs.trans hq.symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
