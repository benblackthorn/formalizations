module

public import ConductorDescent.Applications.MotionNextBit

/-!
# The two possible signs of a binary motion
-/

public section

namespace ConductorDescent.Motion

/-- A constant height on the mask, zero off it. -/
@[expose]
def signed (S : Finset (ZMod 29)) (s : ℤ) : Heights :=
  fun i => if i.toAdd ∈ S then s else 0

/-- A static family of pentagons for one of the two orientations. -/
@[expose]
def Binary (q : ℕ) : Prop :=
  ∃ A B S T s, OddPair S T ∧ (s = 1 ∨ s = -1) ∧ Frame A B (signed S 1) (signed T s) q

end ConductorDescent.Motion
