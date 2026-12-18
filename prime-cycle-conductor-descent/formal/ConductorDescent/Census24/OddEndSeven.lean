module

import ConductorDescent.Census24.OddCoverSeven
public import ConductorDescent.Census24.OddQuarterSeven
import ConductorDescent.Applications.PentagonBill

/-!
# Closure at multiplier 7
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridSeven

open Grid

theorem quarter_complete : (schedule.second rows).Verified [] := by
  refine Count.complete ?_ (by decide +kernel) quarters_checked ?_
  · constructor <;> decide +kernel
  decide +kernel

theorem finished (h : BaseBound) : NoInventory 7 (outputs plan7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply exclude (by decide) (by decide) h good covered
  apply endgame
  let : NeZero (schedule.second rows).q := inferInstanceAs (NeZero 7)
  let : NeZero (schedule.second rows).k := inferInstanceAs (NeZero 2)
  exact exhausted (by decide) h (quarter_complete.round (fun _ => trivial))
    empty_round

end Parity.GridSeven

theorem pure7 (h : BaseBound) (hc : Criterion 2) : PureAt 7 :=
  from7 hc (Parity.GridSeven.finished h)

end ConductorDescent.Census24.OddLabels
