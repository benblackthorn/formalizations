module

public import ConductorDescent.Applications.MotionHat

/-!
# The two nonprincipal time projections

Both projections kill constants. They annihilate one another,
and the nonsquare multiplier two exchanges their values on
characters.
-/

public section

namespace ConductorDescent.Motion

/-- The complementary projections on the two orbits of nonzero frequencies. -/
@[expose]
def projector (p : Bool) : ResidueWord := fun i =>
  let d : ZMod 5 := if i = 1 then 1 else 0
  let h : ZMod 5 := if i.toAdd ^ 14 = 1 then 1 else 0
  let a := 3 * h - 3 * d - 1
  if p then d - 4 - a else a

theorem projector_sum : ∀ p, ∑ i, projector p i = 0 := by decide

theorem projector_product : ∀ p i, convolution (projector p) (projector (!p)) i = 0 := by
  decide +kernel

theorem projector_swap : ∀ p t, projector (!p) (Multiplicative.ofAdd (2 * t)) =
    projector p (Multiplicative.ofAdd t) := by decide

end ConductorDescent.Motion
