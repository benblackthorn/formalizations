module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs

public section
noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Interval
open scoped Classical

variable {Ω ι : Type} [DecidableEq Ω]

/-- The vector vanishes on all coordinates labelled by the chosen subset. -/
@[expose] def holds (t : ι → Ω) (J : Finset Ω) (x : ι → ℂ) :=
  ∀ i, t i ∈ J → x i = 0

/-- The indices label the given set bijectively. -/
structure Tags (t : ι → Ω) (S : Finset Ω) : Prop where
  inj : Function.Injective t
  member : ∀ i, t i ∈ S
  onto : ∀ j ∈ S, ∃ i, t i = j

/-- Rank closure after contraction agrees with forced vanishing of coordinates. -/
structure Match (ρ : Finset Ω → ℕ) (A S : Finset Ω) (t : ι → Ω)
    (V : Submodule ℂ (ι → ℂ)) : Prop where
  labels : Tags t S
  flat : ∀ J ⊆ S, ∀ i, ρ (insert (t i) (A ∪ J)) = ρ (A ∪ J) ↔
    ∀ v : V, holds t J v.val → v.val i = 0

end Deletion.Interval
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
