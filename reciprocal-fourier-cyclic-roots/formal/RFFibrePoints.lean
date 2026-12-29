module

public import RFCompactPoints

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open MvPolynomial Compactness
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {ι : Type*} (F : ι → MvPolynomial ι ℂ)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Solutions of the same equations over any complex algebra. -/
abbrev Point (A : Type*) [CommRing A] [Algebra ℂ A] :=
  {x : ι → A // ∀ i, aeval x (F i) = 0}

/-- Transport of polynomial solutions along a complex algebra homomorphism. -/
noncomputable abbrev baseChange {B : Type*} [CommRing B] [Algebra ℂ B]
    (f : S →ₐ[ℂ] B) (p : Point F S) : Point F B := by
  refine ⟨f ∘ p.val, fun i => ?_⟩
  have e := aeval_unique (f.comp (aeval (R := ℂ) p.val))
  have h : (f.comp (aeval (R := ℂ) p.val)) ∘ X = f ∘ p.val := by
    funext j
    simp only [Function.comp_apply, AlgHom.comp_apply, aeval_X]
  rw [h] at e
  rw [← e, AlgHom.comp_apply, p.property, map_zero]

/-- Universal polynomial solution in the coordinate algebra. -/
noncomputable abbrev generic : Point F (CoordRing F) :=
  ⟨cls F ∘ X, fun i => by rw [← aeval_unique (cls F), cls_zero]⟩

/-- Interpret an assignment of complex scalars as a solution of the same system. -/
noncomputable abbrev scalar (p : solutions F) : Point F ℂ := ⟨p.val, p.property⟩

theorem scalar_read (p : solutions F) :
    baseChange F (atSolution F p) (generic F) = scalar F p := by
  apply Subtype.ext
  exact funext (atSolution_X F p)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
