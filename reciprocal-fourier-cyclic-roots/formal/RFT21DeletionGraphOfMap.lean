module

public import RFT21DeletionCoordsCarrier
public import RFT21DeletionGraphCarrier
public import Mathlib.Algebra.Algebra.Tower

public section

noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open MvPolynomial
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {V : Submodule ℂ (ι → ℂ)} {o e : ι} {w : ι → A}

omit [DecidableEq ι] in
theorem graph_of_map {R : Type*} [CommRing R] [Algebra A R] [Algebra ℂ R]
    [IsScalarTower ℂ A R] (f : Raw ι A →ₐ[A] R)
    (kill : ∀ k, f (equation V o w k) = 0) :
    Graph V o w (fun i => f (X (.inl i))) (fun i => f (X (.inr i))) := by
  have const (a : ℂ) : f (C (algebraMap ℂ A a)) = algebraMap ℂ R a :=
    (f.commutes _).trans (IsScalarTower.algebraMap_apply ℂ A R a).symm
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro c hc
    have h := kill (.inr (.inl ⟨c,hc⟩))
    simpa only [equation,map_sum,map_mul,const,Algebra.smul_def] using h
  · intro v
    have h := kill (.inr (.inr v))
    simpa only [equation,map_sum,map_mul,const,Algebra.smul_def] using h
  · have h := kill (.inl none)
    simpa only [equation,map_sub,map_one,sub_eq_zero] using h
  · intro i
    have h := kill (.inl (some i))
    have c : f (C (w i)) = algebraMap A R (w i) := f.commutes _
    simpa only [equation,map_sub,map_mul,c,sub_eq_zero] using h

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
