module

public import Order25GapPairLiteralStatement
public import Order25FifthProfileStatement

/-! State the bound for the constant profile outside the Fourier spectrum. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

/-- The original plain row chart, with its unshifted offset addresses. -/
@[expose] def printedPlainBoundBoard (D : PhaseTable) : EMatrix :=
  ProfileData.entry ProfileData.plain (fun s k => D (s,k))

/-- The sharper bound in the constant-profile paragraph, and only this
original chart. The signed gap is real defect minus rational defect. -/
@[expose] def printedPlainOffFourierBoundClaim : Prop :=
  ∀ D : PhaseTable,
    (angular (printedPlainBoundBoard D) 1).charpoly ≠ fourier →
    defect ℝ (printedPlainBoundBoard D) ≤ 56 ∧ signed (printedPlainBoundBoard D) ≤ 40

end LegendrePairs.Order25.FifthCensus.GapData
end
