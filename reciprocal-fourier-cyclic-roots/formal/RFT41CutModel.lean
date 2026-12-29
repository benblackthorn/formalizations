module

public import RFT41CutRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

universe u

variable {ι I : Type u} {E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {F : ι → MvPolynomial ι ℂ} {Q : Patch L} {w : I → ℂ}
  {A B : Type u} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- A polynomial presentation of a specified original normalized functor. -/
structure View (F : ι → MvPolynomial ι ℂ) (Q : Patch L) (w : I → ℂ) where
  /-- Correspondence between polynomial roots and normalized solutions over every algebra. -/
  observe (A : Type u) [CommRing A] [Algebra ℂ A] :
    Point F A ≃ Normal L (L Q.j) w A
  natural : ∀ {A B : Type u} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (g : A →ₐ[ℂ] B) (p : Point F A),
      changeNormal g (observe A p) = observe B (baseChange _ g p)

namespace View

variable (V : View F Q w) (ht : ∑ i, w i = 0)

/-- Bijection from the given polynomial roots to the roots in the normalized patch. -/
noncomputable abbrev points
    (A : Type u) [CommRing A] [Algebra ℂ A] :
    Point F A ≃ Point (Q.equations w) A :=
  (V.observe A).trans ((ordinaryPoint Q w A).trans (Q.ordinary w ht A)).symm

omit [DecidableEq I] in
theorem natural_points (g : A →ₐ[ℂ] B) (p : Point F A) :
    baseChange _ g (V.points ht A p) = V.points ht B (baseChange _ g p) := by
  apply (ordinaryPoint Q w B).injective
  change Q.changeRoot g w ((Q.ordinary w ht A).symm (V.observe A p)) =
    (Q.ordinary w ht B).symm (V.observe B (baseChange _ g p))
  rw [Q.ordinary_symm_natural, V.natural]

omit [DecidableEq I] in
theorem change_back (g : A →ₐ[ℂ] B) (p : Point (Q.equations w) A) :
    baseChange _ g ((V.points ht A).symm p) = (V.points ht B).symm (baseChange _ g p) := by
  apply (V.points ht B).injective
  rw [← V.natural_points, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Pair of mutually inverse universal points for the two presentations. -/
noncomputable abbrev pair : Fibre.Pair F (Q.equations w) where
  forward := V.points ht _ (generic _)
  back := (V.points ht _).symm (generic _)
  undo := by rw [V.change_back, liftPoint_generic, Equiv.symm_apply_apply]
  redo := by rw [V.natural_points, liftPoint_generic, Equiv.apply_symm_apply]

/-- Identification of the given coordinate algebra with the patch algebra. -/
noncomputable abbrev quotient : CoordRing F ≃ₐ[ℂ] Q.Scheme w := (V.pair ht).pull.symm

end View

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
