module

import ConductorDescent.Interval.Small.Eight.Lists0
import ConductorDescent.Interval.Small.Eight.Lists25
public import ConductorDescent.Interval.Small.Eight.Lists75
import ConductorDescent.Interval.Small.Eight.Lists139
import ConductorDescent.Interval.Small.Eight.Lists203
import ConductorDescent.Interval.Small.Eight.Lists266
import ConductorDescent.Interval.Small.Eight.Lists328
import ConductorDescent.Interval.Small.Eight.Lists391
import ConductorDescent.Interval.Small.Eight.Lists454
import ConductorDescent.Interval.Small.Eight.Lists517
import ConductorDescent.Interval.Small.Eight.Lists580
import ConductorDescent.Interval.Small.Eight.Lists640
import ConductorDescent.Interval.Small.Eight.Lists696

/-!
# All 718 lists
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

theorem complete : Scanned 0 718 :=
  joinBlocks slice0
    (joinBlocks slice25
    (joinBlocks slice75
    (joinBlocks slice139
    (joinBlocks slice203
    (joinBlocks slice266
    (joinBlocks slice328
    (joinBlocks slice391
    (joinBlocks slice454
    (joinBlocks slice517
    (joinBlocks slice580
    (joinBlocks slice640
    (slice696))))))))))))

end ConductorDescent.Interval.Small.EightSites
