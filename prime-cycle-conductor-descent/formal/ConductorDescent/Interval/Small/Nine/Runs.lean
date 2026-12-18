module

import ConductorDescent.Interval.Small.Nine.Start
import ConductorDescent.Interval.Small.Nine.Lists17
import ConductorDescent.Interval.Small.Nine.Lists58
public import ConductorDescent.Interval.Small.Nine.Lists96
import ConductorDescent.Interval.Small.Nine.Lists142
import ConductorDescent.Interval.Small.Nine.Lists187
import ConductorDescent.Interval.Small.Nine.Lists230
import ConductorDescent.Interval.Small.Nine.Lists270
import ConductorDescent.Interval.Small.Nine.Lists315
import ConductorDescent.Interval.Small.Nine.Lists359
import ConductorDescent.Interval.Small.Nine.Lists403
import ConductorDescent.Interval.Small.Nine.Lists441
import ConductorDescent.Interval.Small.Nine.Lists487
import ConductorDescent.Interval.Small.Nine.Lists531
import ConductorDescent.Interval.Small.Nine.Lists568
import ConductorDescent.Interval.Small.Nine.Lists614
import ConductorDescent.Interval.Small.Nine.Lists667
import ConductorDescent.Interval.Small.Nine.Lists711
import ConductorDescent.Interval.Small.Nine.Lists750
import ConductorDescent.Interval.Small.Nine.Lists795
import ConductorDescent.Interval.Small.Nine.Lists839
import ConductorDescent.Interval.Small.Nine.Lists877

/-!
# All 887 lists
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

theorem complete : Scanned 0 887 :=
  joinBlocks (Scanned.mk start)
    (joinBlocks (Scanned.mk remainder)
    (joinBlocks (Scanned.mk pentagons)
    (joinBlocks slice17
    (joinBlocks slice58
    (joinBlocks slice96
    (joinBlocks slice142
    (joinBlocks slice187
    (joinBlocks slice230
    (joinBlocks slice270
    (joinBlocks slice315
    (joinBlocks slice359
    (joinBlocks slice403
    (joinBlocks slice441
    (joinBlocks slice487
    (joinBlocks slice531
    (joinBlocks slice568
    (joinBlocks slice614
    (joinBlocks slice667
    (joinBlocks slice711
    (joinBlocks slice750
    (joinBlocks slice795
    (joinBlocks slice839
    (slice877)))))))))))))))))))))))

end ConductorDescent.Interval.Small.NineSites
