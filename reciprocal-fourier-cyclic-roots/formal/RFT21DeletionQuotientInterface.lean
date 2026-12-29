module

public import RFT21DeletionFiniteInterface
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import RFT21DeletionGraphOfMap
public section

/- The universal two-sided graph over the parameter algebra A.
   Its opposite space is the annihilator for the bilinear dot product;
   the scalar tower is explicitly the composite through A. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open MvPolynomial
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [CommRing A] [Algebra ℂ A]

variable {V : Submodule ℂ (ι → ℂ)} {o e : ι} {w : ι → A}

theorem coords_finite (stage : Stage V o e w) :
    Module.Finite A (Coords V o w) := by
  let B := Coords V o w
  let f : Raw ι A →ₐ[A] B := Ideal.Quotient.mkₐ A (relations V o w)
  have kill (k : Address V) : f (equation V o w k) = 0 := by
    change Ideal.Quotient.mk (relations V o w) (equation V o w k) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k,rfl⟩)
  have onto : Function.Surjective f :=
    Ideal.Quotient.mkₐ_surjective (R₁ := A) (relations V o w)
  refine finite_of_projection stage (graph_of_map f kill) f onto ?_
  intro i
  cases i <;> rfl

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
