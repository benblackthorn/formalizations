module

public import Order25PrintedProfileCore

/-! Verify the cycle data for the defect maximum in profile 00124. -/

public section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

/-- Fixed-h representative certificate for original profile 00124. -/
theorem verified_00124 : Verified (7 : Fin 10) := by
  refine combineSlices 7 (a0 := 45) (a1 := 7) (a2 := 9) (a3 := 9) (a4 := 7)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
