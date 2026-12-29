module

public import Order25PrintedProfileCore

/-! Verify the cycle data for the defect maximum in profile 00001. -/

public section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

/-- Fixed-h representative certificate for original profile 00001. -/
theorem verified_00001 : Verified (1 : Fin 10) := by
  refine combineSlices 1 (a0 := 45) (a1 := 17) (a2 := 17) (a3 := 17) (a4 := 17)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
