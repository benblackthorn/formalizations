module

public import RFEscapeCapture

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)
  {Λ : Type*} {l : Filter Λ} {w : I → ℂ} {η : Λ → I → ℂ}
  {u : E} {z : Λ → E}

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem scale_log (w : I → ℂ) (z : E) (c : ℂ) :
    logForm L w (c • z) = c⁻¹ • logForm L w z := by
  rw [logForm, logForm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, ← mul_smul]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_left_comm]

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem scale_net (h : Approach L w u l η z) (c : ℂ) (hc : c ≠ 0) :
    Approach L w (c • u) l η (fun k => c • z k) := by
  refine ⟨h.weight, ?_, h.solution.mono ?_⟩
  · intro f
    simp only [map_smul, smul_eq_mul]
    exact tendsto_const_nhds.mul (h.point f)
  · intro k hk
    refine ⟨?_, ?_⟩
    · intro i
      rw [map_smul, smul_eq_mul]
      exact mul_ne_zero hc (hk.1 i)
    · rw [scale_log, hk.2, smul_zero]

theorem scale_lift {D : Circuit I E} (P : Frame D) {ι : Type*} [Fintype ι]
    (b : Basis ι ℂ P.T) (w : I → ℂ) (z : E) (c : ℂ) (hc : c ≠ 0) :
    liftRows P b w (c • z) = liftRows P b w z := by
  have hx : tilt P b (c • z) = tilt P b z := by
    funext i
    simp only [tilt, map_smul, smul_eq_mul, mul_div_mul_left _ _ hc]
  have hd : denoms P (c • z) = denoms P z := by
    funext i
    simp only [denoms, map_smul, smul_eq_mul, mul_div_mul_left _ _ hc]
  simp only [liftRows, normal, radius, hx, hd, map_smul, smul_eq_mul, mul_div_mul_left _ _ hc]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
