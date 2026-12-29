module

public import Order25LinesShiftJoin
import Order25LinesAdvanceJoin
import Order25LinesMirrorCost
import Order25TwiceCost

/-! Count the 284,041 ordinary classes of fifth-root Hadamard matrices of order 25 with a row
translation. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open LegendrePairs.Order25.FourByFour (grid)

theorem twice_scores : RemainingTame twice .four := by
  intro q h
  refine (_root_.Order25.RowIncidence.Geometry.Twice.centered q h).trans ?_
  have hn : (-1 : F) = 4 := by decide
  by_cases hq : q.val = 4 <;> simp [hn,hq,grid]

/-- Ordinary physical fifth-root row-arm classes. The deck is not enlarged
    by transpose or by a separate alphabet automorphism. -/
theorem row_arm_count : Fintype.card Classes = 284041 :=
  from_mixed Tame.mirror_scores twice_scores

end LegendrePairs.Order25.Lines.Orbit
