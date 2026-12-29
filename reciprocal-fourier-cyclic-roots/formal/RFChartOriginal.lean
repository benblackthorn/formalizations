module

public import RFChartRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)

theorem Circuit.omega_apply (A : Circuit I E) (w : I → ℂ) (z k : E) :
    A.omega w z k = ∑ i, w i * (A.ell i k / A.ell i z) := by
  simp only [Circuit.omega, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
