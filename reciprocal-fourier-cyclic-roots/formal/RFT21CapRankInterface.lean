module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

public section
noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
open Module

variable {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable (L : ι → V)

/-- Span of the rows with labels in the given finite set. -/
@[expose] def block (A : Finset ι) : Submodule ℂ V :=
  Submodule.span ℂ (L '' (A : Set ι))

/-- Complex dimension of the selected row span. -/
@[expose] def rowRank (A : Finset ι) : ℕ := finrank ℂ (block L A)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
end
