module

public import RFT21DeletionBoxInterface
public import Mathlib.Algebra.MvPolynomial.Basic
public import RFT21DeletionRawCarrier
public section

/- All coefficients come from A and all variables are labelled
   primal or opposite coordinates. Surjectivity is discharged in the
   universal quotient, not inferred from complex closed points. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A R : Type*} [CommRing A] [CommRing R]
variable [Algebra ℂ A] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
variable {V : Submodule ℂ (ι → ℂ)} {o e : ι} {w : ι → A} {x d : ι → R}

theorem finite_of_projection (stage : Stage V o e w) (graph : Graph V o w x d)
    (f : Raw ι A →ₐ[A] R) (onto : Function.Surjective f)
    (gen : ∀ i, f (MvPolynomial.X i) = Sum.elim x d i) : Module.Finite A R := by
  let W := bounded A x d
  let : Module.Finite A W := box_finite x d
  have covers (u : R) : u ∈ W := by
    obtain ⟨p,rfl⟩ := onto u
    induction p using MvPolynomial.induction_on with
    | C b =>
      change f (algebraMap A (Raw ι A) b) ∈ W
      rw [f.commutes]
      simpa only [Algebra.smul_def,mul_one] using W.smul_mem b (has_one stage graph)
    | add p q hp hq =>
      rw [map_add]
      exact W.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,gen,mul_comm]
      exact stable stage graph i _ hp
  have sur : Function.Surjective W.subtype := fun u => ⟨⟨u,covers u⟩,rfl⟩
  exact Module.Finite.of_surjective W.subtype sur

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
