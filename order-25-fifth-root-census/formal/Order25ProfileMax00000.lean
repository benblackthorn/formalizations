module

public import Order25PrintedProfileCore

/-! Verify the cycle data for the defect maximum in profile 00000. -/

public section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

/-- Fixed-h representative certificate for original profile 00000. -/
theorem verified_00000 : Verified (0 : Fin 10) := by
  refine combineSlices 0 (a0 := 45) (a1 := 25) (a2 := 25) (a3 := 25) (a4 := 25)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
