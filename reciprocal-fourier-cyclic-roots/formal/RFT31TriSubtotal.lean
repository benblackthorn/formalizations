module

public import RFT31TriPower
public import RFT31TriMean
public import RFT31TriColor
public import RFT31TriTime
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

open RigidTrace

variable {ξ ω : ℂ} {w : Word}

theorem same_subtotal (hp : accepted w) (hξ : IsPrimitiveRoot ξ 9)
    (hω : IsPrimitiveRoot ω 26) (S : Finset Time) (q : ℚ)
    (hq : ∑ k ∈ S, fromLags w ξ ω k = (q : ℂ)) :
    ∑ k ∈ S, correction w ξ k = 12 * (q : ℂ) := by
  obtain ⟨hz, ha⟩ := fixed_values hp hξ hω
  rw [fourier w hξ hω] at hz ha
  calc
    _ = ∑ k ∈ S, ∑ t ∈ units12, fromLags w ξ (ω ^ powerIndex t) k :=
      Finset.sum_congr rfl fun k _ => (split_time hω hz ha k).symm
    _ = ∑ _t ∈ units12, (q : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro t ht
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp ht
      exact transfer_sum hξ hω w S q hq (Finset.mem_range.mp hm) hn
    _ = _ := by rw [Finset.sum_const, size12, nsmul_eq_mul]; norm_num

theorem remove_tilt (hp : accepted w) (hξ : IsPrimitiveRoot ξ 9) (k : Time) :
    correction w ξ k + correction w (ξ ^ 4) k + correction w (ξ ^ 7) k =
    36 * target k := by
  unfold correction
  linear_combination tilt k * lag_mean hp.2.2 hξ

theorem scalar_subtotal (hp : accepted w) (hξ : IsPrimitiveRoot ξ 9)
    (hω : IsPrimitiveRoot ω 26) (S : Finset Time) (q : ℚ)
    (hq : ∑ k ∈ S, fromLags w ξ ω k = (q : ℂ)) :
    (q : ℂ) = 27 * (S.card : ℂ) - (if (0 : Time) ∈ S then 26 else 0) := by
  have h4 := transfer_color hξ hω w S q hq (by decide : Nat.Coprime 157 234)
    (by decide : 157 % 9 = 4) (by decide)
  have h7 := transfer_color hξ hω w S q hq (by decide : Nat.Coprime 79 234)
    (by decide : 79 % 9 = 7) (by decide)
  have p4 : IsPrimitiveRoot (ξ ^ 4) 9 := hξ.pow_of_coprime _ (by decide)
  have p7 : IsPrimitiveRoot (ξ ^ 7) 9 := hξ.pow_of_coprime _ (by decide)
  apply mul_left_cancel₀ (show (36 : ℂ) ≠ 0 by norm_num)
  calc
    _ = (∑ k ∈ S, correction w ξ k) + (∑ k ∈ S, correction w (ξ ^ 4) k) +
        (∑ k ∈ S, correction w (ξ ^ 7) k) := by
          rw [same_subtotal hp hξ hω S q hq, same_subtotal hp p4 hω S q h4,
            same_subtotal hp p7 hω S q h7]
          ring
    _ = ∑ k ∈ S, 36 * target k := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => remove_tilt hp hξ k
    _ = _ := by
      unfold target
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' S 0 (fun _ => (26 : ℂ)), mul_comm (S.card : ℂ)]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
