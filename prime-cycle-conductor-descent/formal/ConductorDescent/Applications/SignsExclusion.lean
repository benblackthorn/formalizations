module

public import ConductorDescent.Applications.SignsThird
import ConductorDescent.Applications.PentagonBill

/-!
# The signed exclusion at twenty-four

The independent counts for the three refinements are 1,031,
29,536 and 524,812. The last comparison reports no surviving
pair with a nonplain parent.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Grid


theorem paired : signs.first.Verified pairs := by
  refine Count.complete ?_ (by decide +kernel) Signs.first ?_
  · constructor <;> decide +kernel
  decide +kernel

theorem quartered : (signs.second pairs).Verified quarters := by
  refine Count.complete ?_ (by decide +kernel) Signs.second ?_
  · constructor <;> decide +kernel
  decide +kernel

theorem finished : (signs.third quarters).Verified [] := by
  refine Count.complete ?_ (by decide +kernel) Signs.third ?_
  · constructor <;> decide +kernel
  decide +kernel

/-- No signed pair with the projected half-turn has a nonplain inventory. -/
theorem exclusion : Exclusion (q := 2) True (fun _ _ => True) := by
  let : NeZero signs.q := inferInstanceAs (NeZero 2)
  exact Schedule.exclusion (fun _ => trivial) paired quartered finished

end ConductorDescent.Pentagon.Signs
