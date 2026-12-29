module

public import RFT21DeletionSpikeCarrier
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs

public section

noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A R : Type*} [CommRing A] [CommRing R]
variable [Algebra ℂ A] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]

/-- Nonempty sums away from the anchor are units except possibly at the removed singleton. -/
@[expose] def Usable (o e : ι) (w : ι → A) : Prop :=
  ∀ H : Finset ι, H.Nonempty → o ∉ H → H ≠ {e} →
    ∃ c : A, c * (∑ i ∈ H, w i) = 1

/-- A removable nonloop and noncoloop away from the anchor with usable weights. -/
structure Stage (V : Submodule ℂ (ι → ℂ)) (o e : ι) (w : ι → A) : Prop where
  away : e ≠ o
  col : spike e ∉ V
  loop : ∃ v : V, v.val e ≠ 0
  usable : Usable o e w

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
