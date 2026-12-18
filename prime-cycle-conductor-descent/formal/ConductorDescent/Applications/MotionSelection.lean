module

public import ConductorDescent.Applications.MotionParity
public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.MotionCriterion

/-!
# A finite obstruction to stabilization

Each candidate uses a small anchor, two bounded height words
and one collection of partitions with constant heights on
each pentagon. The parity masks obey the independent binary
autocorrelation condition.
-/

public section

namespace ConductorDescent

open Motion

theorem failure_iff_selection :
    ¬StableFrom 2 ↔ Selection 5 12 ∨ Selection 25 2 := by
  rw [failure_iff_motion, mobile_iff_selection (by decide : 5 ≠ 0),
    mobile_iff_selection (by decide : 25 ≠ 0)]

end ConductorDescent
