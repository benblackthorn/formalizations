module

public import RFT31OrbitSumTransfer

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity

variable {ω : ℂ} {x w P : Time → ℂ} {T : Finset Time} {n : ℕ} {z a : R}

theorem collapsed (hs : rowSource ω P w) (T : Finset Time) :
    subtotal w T 0 = (T.card : ℂ) + 26 * (oddCount T : ℂ) := by
  have h₀ := hs.2.2.1
  have h₁ := hs.2.2.2
  calc
    _ = ∑ k ∈ T, (1 + 26 * (((if parity k then 1 else 0 : ℤ)) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [turnZero]
      cases parity k <;> norm_num [anchor,h₀,h₁]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,oddCount,Int.cast_sum,Finset.sum_const,
        nsmul_eq_mul,mul_one]

theorem completeTurns (hω : IsPrimitiveRoot ω 26) (hs : rowSource ω P w)
    (ht : (∑ k ∈ T, w k) = 26 * (n : ℂ)) (a : R) :
    subtotal w T a = 26*(n : ℂ) + if a = 0 then (residue T n : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst a
    rw [collapsed hs,ite_eq_left rfl]
    simp only [residue,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
    ring
  · rw [ite_eq_right ha,add_zero,atUnits hω hs ht ha]

theorem projectAnchor (hω : IsPrimitiveRoot ω 26) (hs : rowSource ω P w)
    (ht : (∑ k ∈ T, w k) = 26 * (n : ℂ)) (hz : z ≠ 0) :
    (∑ a : R, ch ω a (-z) * subtotal w T a) = (residue T n : ℂ) := by
  have hu : (∑ a : R, ch ω a (-z)) = 0 := by
    unfold ch
    rw [CongruenceTorus.character_total (rootPrimitive hω),ite_eq_right (neg_ne_zero.mpr hz)]
  have h₀ : ch ω 0 (-z) = 1 := by
    change (root ω ^ 0) ^ (-z).val = 1
    rw [pow_zero,one_pow]
  simp only [completeTurns hω hs ht,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,hu,zero_mul,zero_add]
  rw [Finset.sum_eq_single 0]
  · rw [ite_eq_left rfl,h₀,one_mul]
  · intro i _ hi
    rw [ite_eq_right hi,mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit
