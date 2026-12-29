module

public import RFCircuitForce

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)

/-- Every labelled form is nonzero at the chosen point. -/
abbrev Circuit.Ordinary (A : Circuit I E) (z : E) : Prop := ∀ i, A.ell i z ≠ 0

/-- Weighted sum of the forms divided by their values at the point. -/
noncomputable abbrev Circuit.omega (A : Circuit I E) (w : I → ℂ) (z : E) : Module.Dual ℂ E :=
  ∑ i, (w i / A.ell i z) • A.ell i

/-- Distinguished direction displaced by a tangent vector. -/
noncomputable abbrev Frame.dir (x : P.T) : E := P.v + (x : E)

/-- Point reached from the incident vector along the displaced direction. -/
noncomputable abbrev Frame.chart (s : ℂ) (x : P.T) : E := P.u + s • P.dir x

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
