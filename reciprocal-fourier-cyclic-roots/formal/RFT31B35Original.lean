module

public import RFT31B35Mirror

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

theorem lag_B35 {q ω : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (z : ℂ) (k : Label) :
    lagAt p35B q ω z k = lagAt p35A q (ω^25) (-z)⁻¹ k := by
  have h := turns35 hω k
  have hi : ((ω^k.val)⁻¹)^26=1 := by rw [inv_pow,h,inv_one]
  refine phase_lag35 hω k 6 (wave_B35 hq h z) ?_
  have e : (-(z⁻¹))⁻¹ = ((-z)⁻¹)⁻¹ := by rw [← inv_neg]
  rw [wave_B35 (inverse_twelve30 hq) hi,e]

theorem residual_B35 {q ω : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (z : ℂ) (S : Mask) (tgt : ℤ) :
    residual p35B q ω z S tgt = residual p35A q (ω^25) (-z)⁻¹ S tgt := by
  simp only [residual,lag_B35 hq hω]

/-- The original coefficient root is unchanged. Reversal changes
the Fourier root, not any index, selection bit or target. -/
theorem avoids_B35 : Avoids p35B := by
  intro q ω z hq hω hz S hs hl tgt hzero
  have hω' : IsPrimitiveRoot (ω^25) 26 := hω.pow_of_coprime 25 (by decide)
  obtain ⟨n,hn,ez⟩ := hz
  have ti : ∃ m : ℕ, 0<m ∧ ((-z)⁻¹)^m=1 := by
    refine ⟨2*n,Nat.mul_pos (by decide) hn,?_⟩
    rw [inv_pow,pow_mul,neg_sq,← pow_mul,Nat.mul_comm 2 n,pow_mul,ez,one_pow,inv_one]
  exact avoids_A35 q (ω^25) (-z)⁻¹ hq hω' ti S hs hl tgt
    ((residual_B35 hq hω z S tgt).symm.trans hzero)

end RFT31.OriginalSix.Pilot
