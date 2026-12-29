module

public import Order25PrintedOrdinaryStatement
import Order25PrintedOrdinaryControls

/-! Prove the ordinary class counts from the ten profile calculations. -/

public section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

/-- Read the ten local cardinalities on the original panels, not their sum. -/
theorem printedOrdinaryClasses : printedOrdinaryClaim :=
  GapPair.Projected.FourierRigidity.Roster.printed_ordinary_count_at

end LegendrePairs.Order25.FifthCensus.ProfileData
