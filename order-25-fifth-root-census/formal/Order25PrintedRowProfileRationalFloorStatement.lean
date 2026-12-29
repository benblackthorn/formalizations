module

public import Order25GapPairLiteralStatement
public import Order25FifthProfileStatement

/-! State the rational defect bound for the row profiles. -/

public section

namespace LegendrePairs.Order25.FifthCensus.GapData

/-- The rational defect floor for every original direction tuple and phase. -/
@[expose] def printedRowProfileRationalFloorClaim : Prop :=
  ∀ (P : ProfileData.Directions) (T : PhaseTable),
    16 ≤ defect ℚ (ProfileData.entry P (fun s k => T (s,k)))

end LegendrePairs.Order25.FifthCensus.GapData

end
