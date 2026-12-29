module

public import RFT31A34Trace

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- The actual parameter is t=q³/z. Its positive and reciprocal
coefficients use the original mask, including both endpoint labels. -/
theorem avoids_A34 : Avoids p34A := by
  intro q ω z hq hω hz S hs hl tgt hzero
  obtain ⟨n,hn,ez⟩ := hz
  have ti : ∃ m : ℕ, 0<m ∧ (z⁻¹)^m=1 :=
    ⟨n,hn,by rw [inv_pow,ez,inv_one]⟩
  obtain ⟨_,nt,tt⟩ := torsion_phase hq ti
  have hu := (original_cubic hq).pow_eq_one
  have hy := (fourier_square hω).pow_eq_one
  have hA : (mass S tgt : ℂ) ≠ 0 := by exact_mod_cast mass_ne S tgt hs hl
  have e := (residual_A34 hq hω nt S tgt).symm.trans hzero
  refine four_zero34 (trace_data34 (q^4) hy S false) (trace_data34 (q^4) hy S true)
    hu hy nt tt hA ?_
  have hd : (q^4)^2-q^4 = skew31 q :=
    congrArg (fun a : ℂ => a-q^4) (pow_mul q 4 2).symm
  unfold root31 coefficient34
  rw [hd]
  linear_combination (q^3*z⁻¹)*e -
    (skew31 q*slope34 (ω^2) S true)*mul_inv_cancel₀ nt

end RFT31.OriginalSix.Pilot
