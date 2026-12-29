module

public import RFT31RigidAverage
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

theorem rational_sum {ξ ω : ℂ} (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    (w : Word) (hz : fromLags w ξ ω 0 = 1) (ha : fromLags w ξ ω 13 = 27)
    (hc : autocorrelation w ξ 13 = -1) (S : Finset Time) (q : ℚ)
    (hq : ∑ k ∈ S, fromLags w ξ ω k = (q : ℂ)) :
    (q : ℂ) = 27 * (S.card : ℂ) - (if (0 : Time) ∈ S then 26 else 0) := by
  apply mul_left_cancel₀ (show (12 : ℂ) ≠ 0 by norm_num)
  calc
    _ = ∑ _t ∈ units12, (q : ℂ) := by rw [Finset.sum_const, size12, nsmul_eq_mul]; norm_num
    _ = ∑ t ∈ units12, ∑ k ∈ S, fromLags w ξ (ω ^ powerIndex t) k := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp ht
      exact (transfer_sum hξ hω w S q hq (Finset.mem_range.mp hm) hn).symm
    _ = ∑ k ∈ S, 12 * (27 - (if k = 0 then (26 : ℂ) else 0)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => trace_label hω w ξ hz ha hc k
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' S 0 (fun _ => (26 : ℂ)), mul_comm (S.card : ℂ)]

theorem extreme_card (S : Finset Time) (z : ℤ)
    (h : 26 * (z : ℂ) = 27 * (S.card : ℂ) - (if (0 : Time) ∈ S then 26 else 0)) :
    S = ∅ ∨ S = Finset.univ := by
  have hv : ∃ d : ℤ, (S.card : ℤ) = 26 * d := by
    by_cases he : (0 : Time) ∈ S
    · rw [ite_eq_left he] at h
      have hz : 26 * z = 27 * (S.card : ℤ) - 26 := by exact_mod_cast h
      exact ⟨z - (S.card : ℤ) + 1, by omega⟩
    · rw [ite_eq_right he, sub_zero] at h
      have hz : 26 * z = 27 * (S.card : ℤ) := by exact_mod_cast h
      exact ⟨z - (S.card : ℤ), by omega⟩
  have hc : Fintype.card Time = 26 := ZMod.card 26
  have hb := S.card_le_univ
  obtain ⟨d, hd⟩ := hv
  have hsize : S.card = 0 ∨ S.card = 26 := by omega
  rcases hsize with he | he
  · exact Or.inl (Finset.card_eq_zero.mp he)
  · exact Or.inr (S.eq_univ_of_card (he.trans hc.symm))

theorem screen {ξ ω : ℂ} (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    (w : Word) (hz : energy w ξ ω 0 = 1) (ha : energy w ξ ω 13 = 27)
    (hc : autocorrelation w ξ 13 = -1) : twoTests (energy w ξ ω) := by
  have f : energy w ξ ω = fromLags w ξ ω := funext (fourier w hξ hω)
  rw [f] at hz ha ⊢
  have hr := rational_sum hξ hω w hz ha hc
  refine ⟨hr, ?_⟩
  intro S z hs
  apply extreme_card S z
  have hq : ((26 * (z : ℚ) : ℚ) : ℂ) = 26 * (z : ℂ) := by norm_num
  rw [← hq]
  exact hr S _ (hs.trans hq.symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
