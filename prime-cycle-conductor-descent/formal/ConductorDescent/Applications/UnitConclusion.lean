module

public import ConductorDescent.Applications.MotionParity
public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.UnitAnchor
import ConductorDescent.Applications.MotionSelection
import ConductorDescent.Applications.MotionCriterion

/-!
# A single anchor alphabet for length twenty-nine

An obstruction to stabilization always has a height assignment
with absolute value at most twelve, through a pair of fifth-root
rows. It suffices to rule out these frames.
-/

public section

namespace ConductorDescent

open Motion

theorem failure_iff_fifth_selection :
    ¬StableFrom 2 ↔ Selection 5 12 := by
  constructor
  · intro h
    obtain ⟨A, B, hp, hc⟩ := conductor_dichotomy.resolve_left h 3 (by decide)
    exact (mobile_iff_selection (by decide : 5 ≠ 0)).mp (UnitLift.centered hp hc).2
  exact fun h => failure_iff_selection.mpr (Or.inl h)

end ConductorDescent
