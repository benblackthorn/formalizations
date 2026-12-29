module

public import RFT21DeletionOffInterface
public import Mathlib.Algebra.Algebra.Tower

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open scoped BigOperators Classical

section Rows
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Primal and dual coordinates satisfy their respective annihilator equations. -/
structure LinearRows (V : Submodule ℂ (ι → ℂ)) (x d : ι → R) : Prop where
  left : ∀ c, off V c → (∑ i, c i • x i) = 0
  right : ∀ v : V, (∑ i, v.val i • d i) = 0

end Rows

section GraphData
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A R : Type*} [CommRing A] [CommRing R]
variable [Algebra ℂ A] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]

/-- Linear constraints, anchor and prescribed coordinatewise products. -/
structure Graph (V : Submodule ℂ (ι → ℂ)) (o : ι) (w : ι → A) (x d : ι → R) : Prop where
  linear : LinearRows V x d
  anchor : x o = 1
  rows : ∀ i, x i * d i = algebraMap A R (w i)

end GraphData

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
