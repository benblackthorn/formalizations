module

public import RFChartRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)

/-- Linear perturbation of the circuit weights. -/
noncomputable abbrev Circuit.deform (A : Circuit I E) (m : I → ℂ) (ε : ℂ) (i : I) :=
  A.w i + ε * m i

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
