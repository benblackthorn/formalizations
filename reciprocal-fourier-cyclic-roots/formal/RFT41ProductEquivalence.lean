module

public import RFT41ProductPoints

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Deletion Compactness Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L) (d : I)
  {S : Type*} [CommRing S] [Algebra ℂ S]

variable (hj : P.j ≠ d) {ε : ℂ} (he : ε ≠ 0)
  {A : Type*} [CommRing A] [Algebra ℂ A]

theorem natural (f : S →ₐ[ℂ] A) (x : Point (P.equations (weights P d ε)) S) :
    baseChange _ f (onPoints P d hj he S x) =
      onPoints P d hj he A (baseChange _ f x) :=
  Subtype.ext (rescale_natural P d f ε x.val)

theorem natural_back (f : S →ₐ[ℂ] A) (x : Point (moving P d ε) S) :
    baseChange _ f ((onPoints P d hj he S).symm x) =
      (onPoints P d hj he A).symm (baseChange _ f x) :=
  Subtype.ext (rescale_natural P d f ε⁻¹ x.val)

/-- Comparison of the weighted equations and the moving product equations. -/
noncomputable abbrev comparison :
    Fibre.Pair (P.equations (weights P d ε)) (moving P d ε) where
  forward := onPoints P d hj he _ (generic _)
  back := (onPoints P d hj he _).symm (generic _)
  undo := by rw [natural_back, liftPoint_generic, Equiv.symm_apply_apply]
  redo := by rw [natural, liftPoint_generic, Equiv.apply_symm_apply]

/-- Exact moving quotient. The nonzero-parameter hypothesis is indispensable. -/
noncomputable abbrev pull :
    CoordRing (moving P d ε) ≃ₐ[ℂ] P.Scheme (weights P d ε) :=
  (comparison P d hj he).pull

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
