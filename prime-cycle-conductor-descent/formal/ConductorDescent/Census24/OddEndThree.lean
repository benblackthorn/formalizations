module

public import ConductorDescent.Census24.OddEighthThree
import ConductorDescent.Applications.PentagonBill
import ConductorDescent.Census24.OddCoverThree

/-!
# Closure at multiplier 3
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

open Grid

theorem quarter_complete : (schedule.second rows).Verified quarters := by
  refine Count.complete ?_ (by decide +kernel) quarters_checked ?_
  · constructor <;> decide +kernel
  decide +kernel

theorem eighth_complete : (schedule.third quarters).Verified [] := by
  refine Count.complete ?_ (by decide +kernel) eighths_checked ?_
  · constructor <;> decide +kernel
  decide +kernel

theorem finished (h : BaseBound) : NoInventory 3 (outputs plan3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply exclude (by decide) (by decide) h good covered
  apply endgame
  let : NeZero (schedule.second rows).q := inferInstanceAs (NeZero 3)
  let : NeZero (schedule.second rows).k := inferInstanceAs (NeZero 2)
  let : NeZero (schedule.third quarters).q := inferInstanceAs (NeZero 3)
  let : NeZero (schedule.third quarters).k := inferInstanceAs (NeZero 4)
  exact exhausted (by decide) h (quarter_complete.round (fun _ => trivial))
    (eighth_complete.round (fun _ => trivial))

end Parity.GridThree

theorem pure3 (h : BaseBound) (hc : Criterion 2) : PureAt 3 :=
  from3 hc (Parity.GridThree.finished h)

end ConductorDescent.Census24.OddLabels
