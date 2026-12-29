module

public import RFT41SplitCommon
import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre ProductRow

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- Identify the full quotient with one more principal quotient of the common algebra. -/
noncomputable abbrev identify (F : P.J → MvPolynomial P.J ℂ)
    (f : MvPolynomial P.J ℂ) (v : Uncut P d)
    (h : relations F = commonIdeal P d ⊔ Ideal.span {f}) (hv : project P d f = v) :
    CoordRing F ≃ₐ[ℂ] Cut v :=
  (Ideal.quotientEquivAlgOfEq ℂ h).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ ℂ (commonIdeal P d) (Ideal.span {f})).symm.trans
      (Ideal.quotientEquivAlgOfEq ℂ (J := Ideal.span {v}) (by
        rw [Ideal.map_span, Set.image_singleton]
        exact congrArg (fun y : Uncut P d => Ideal.span {y}) hv)))

/-- Erasure algebra as the quotient by the inverse variable. -/
noncomputable abbrev onY : CoordRing (eraseRows P d) ≃ₐ[ℂ] Cut (yslot P d) :=
  identify P d (eraseRows P d) (MvPolynomial.X (slot P d)) (yslot P d)
    (split_rows P d (MvPolynomial.X (slot P d))) rfl

/-- Slice algebra as the quotient by the distinguished form. -/
noncomputable abbrev onG : CoordRing (sliceRows P d) ≃ₐ[ℂ] Cut (linearSlot P d) :=
  identify P d (sliceRows P d) (pole P d) (linearSlot P d) (split_rows P d (pole P d)) rfl

/-- Central algebra as the quotient by the product of the two factors. -/
noncomputable abbrev onProduct : CoordRing (ProductPencil.centre P d) ≃ₐ[ℂ]
    Cut (yslot P d * linearSlot P d) :=
  identify P d (ProductPencil.centre P d) (MvPolynomial.X (slot P d) * pole P d)
    (yslot P d * linearSlot P d)
    (by rw [centre_eq, split_rows]) (map_mul (project P d) _ _)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
