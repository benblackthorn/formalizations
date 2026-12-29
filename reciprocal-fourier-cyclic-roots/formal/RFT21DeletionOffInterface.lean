module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Basic.Complex.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Bilinear annihilation of a submodule of indexed complex vectors. -/
@[expose] def off (V : Submodule ℂ (ι → ℂ)) (c : ι → ℂ) : Prop :=
  ∀ v : V, (∑ i, c i * v.val i) = 0

end
end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
