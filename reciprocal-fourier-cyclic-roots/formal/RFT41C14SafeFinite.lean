module

public import RFT41C14SafeBasket

public section

/- Span the actual universal quotient; no reducedness assumption. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Support
open scoped Classical
open Minor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Exponents
variable {A R : Type*} [CommRing A] [CommRing R]
variable [Algebra ℂ A] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
variable {V : Submodule ℂ (ι → ℂ)} {o : ι} {w : ι → A} {x d : ι → R}

theorem finite_of_projection (ok : Safe V w) (total : ∑ i, w i = 0) (graph : Graph V o w x d)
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
      simpa only [Algebra.smul_def,mul_one] using W.smul_mem b (has_one ok total graph)
    | add p q hp hq =>
      rw [map_add]
      exact W.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,gen,mul_comm]
      exact stable ok total graph i _ hp
  have sur : Function.Surjective W.subtype := fun u => ⟨⟨u,covers u⟩,rfl⟩
  exact Module.Finite.of_surjective W.subtype sur

theorem coords_finite (ok : Safe V w) (total : ∑ i, w i = 0) :
    Module.Finite A (Coords V o w) := by
  let B := Coords V o w
  let f : Raw ι A →ₐ[A] B := Ideal.Quotient.mkₐ A (relations V o w)
  have kill (k : Address V) : f (equation V o w k) = 0 := by
    change Ideal.Quotient.mk (relations V o w) (equation V o w k) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k,rfl⟩)
  have onto : Function.Surjective f :=
    Ideal.Quotient.mkₐ_surjective (R₁ := A) (relations V o w)
  refine finite_of_projection ok total (graph_of_map f kill) f onto ?_
  intro i
  cases i <;> rfl

end Deletion.Support
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
