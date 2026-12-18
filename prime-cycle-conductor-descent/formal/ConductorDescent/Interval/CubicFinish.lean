module

public import ConductorDescent.Interval.CubicGoals
import ConductorDescent.Interval.CubicLeft
import ConductorDescent.Interval.CubicInitial
import ConductorDescent.Interval.CubicRight

/-!
# Neither table can be refined

The left table needs only the initial linear equations.
For the right table first obtain the extra sum and add
it to the linear equations before the final three tests.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Lift

theorem left_blocked : Blocked (count Prism.left) :=
  close left_linear (fun v _ => no_extra v) leftThree_ok leftFive_ok leftOne_ok

theorem right_blocked : Blocked (count Prism.right) := by
  refine close right_linear ?_ rightThree_ok rightFive_ok rightOne_ok
  intro v h g m
  obtain rfl := List.mem_singleton.mp m
  exact initialSum_ok.forces initial_linear h (no_extra v)

end ConductorDescent.Interval.Cubic
