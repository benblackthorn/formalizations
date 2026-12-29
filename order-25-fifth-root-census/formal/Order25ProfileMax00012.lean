module

public import Order25PrintedProfileCore

/-! Verify the cycle data for the defect maximum in profile 00012. -/

public section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

/-- Fixed-h representative certificate for original profile 00012. -/
theorem verified_00012 : Verified (3 : Fin 10) := by
  refine combineSlices 3 (a0 := 45) (a1 := 9) (a2 := 11) (a3 := 11) (a4 := 9)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
