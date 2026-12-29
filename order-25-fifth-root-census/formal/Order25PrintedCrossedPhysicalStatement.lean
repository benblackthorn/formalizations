module

public import Order25PrintedCrossedAffineStatement
public import Order25PrintedPhaseStatement

/-! State the crossed action on the physical phases and its fixed-class criterion. -/

public section
noncomputable section
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
namespace Affine

open LegendrePairs.Order25.FifthCensus.ProfileData (PhysicalPhaseBoard physicalFourStrips Offsets)

/-- The physical phase quotient and its ordered affine labels. A board takes k first and an
offset table takes s first. -/
@[expose] def printedCrossedPhysicalClaim : Prop :=
  let P := physicalFourStrips LegendrePairs.Order25.FifthCensus.ProfileData.plain
  let q := P.mkQ
  let move : Aff → PhysicalPhaseBoard → PhysicalPhaseBoard :=
    fun c X i => X (i.2,c.1.val*i.1+c.2)
  printedCrossedAffineClaim ∧
  (∀ D E : Offsets, q (fun i => D i.2 i.1) = q (fun i => E i.2 i.1) ↔
    LegendrePairs.Order25.FifthCensus.ProfileData.strip
      LegendrePairs.Order25.FifthCensus.ProfileData.plain D E) ∧
  ∃ T : Grid ≃ₗ[ZMod 5] (PhysicalPhaseBoard ⧸ P),
    (∀ b : Grid, T b = q (fun i =>
      (b.1.1*i.1^2 + b.1.2.1*i.1^3 + b.1.2.2*i.1^4)*i.2^2 +
      (b.2.1.1*i.1^2 + b.2.1.2.1*i.1^3 + b.2.1.2.2*i.1^4)*i.2^3 +
      (b.2.2.1*i.1^2 + b.2.2.2.1*i.1^3 + b.2.2.2.2*i.1^4)*i.2^4)) ∧
    (∀ c : Aff, ∀ X : PhysicalPhaseBoard,
      q (move c X) = T (J c.1.val c.2 (T.symm (q X)))) ∧
    ∀ c : Aff, ∃ U : Submodule (ZMod 5) (PhysicalPhaseBoard ⧸ P),
      (∀ X : PhysicalPhaseBoard, q X ∈ U ↔ q X = q (move c X)) ∧
      Module.finrank (ZMod 5) U = (![6,2,3,1,1] : Fin 5 → ℕ) (crossedType c)

end Affine
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
end
