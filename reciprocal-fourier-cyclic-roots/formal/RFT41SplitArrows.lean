module

public import RFT41SplitQuotient

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre ProductRow

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- Linear over ℂ, not a unital algebra homomorphism. -/
noncomputable abbrev includeSlice :
    CoordRing (sliceRows P d) →ₗ[ℂ] CoordRing (ProductPencil.centre P d) :=
  (onProduct P d).symm.toLinearMap.comp
    ((ProductRow.times ℂ (yslot P d) (linearSlot P d)).comp (onG P d).toLinearMap)

/-- Linear quotient map from the central product algebra to the erasure algebra. -/
noncomputable abbrev toDeletion :
    CoordRing (ProductPencil.centre P d) →ₗ[ℂ] CoordRing (eraseRows P d) :=
  (onY P d).symm.toLinearMap.comp
    ((ProductRow.drop ℂ (yslot P d) (linearSlot P d)).comp (onProduct P d).toLinearMap)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
