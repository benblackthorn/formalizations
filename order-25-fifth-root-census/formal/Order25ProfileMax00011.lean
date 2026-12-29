module

public import Order25PrintedProfileCore

/-! Verify the cycle data for the defect maximum in profile 00011. -/

public section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

/-- Fixed-h representative certificate for original profile 00011. -/
theorem verified_00011 : Verified (2 : Fin 10) := by
  refine combineSlices 2 (a0 := 45) (a1 := 13) (a2 := 9) (a3 := 9) (a4 := 13)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
