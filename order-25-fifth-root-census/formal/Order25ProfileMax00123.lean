module

public import Order25PrintedProfileCore

/-! Verify the cycle data for the defect maximum in profile 00123. -/

public section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

/-- Fixed-h representative certificate for original profile 00123. -/
theorem verified_00123 : Verified (6 : Fin 10) := by
  refine combineSlices 6 (a0 := 45) (a1 := 9) (a2 := 9) (a3 := 9) (a4 := 9)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
