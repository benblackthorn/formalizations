module

public import ConductorDescent.Applications.FoldedRegion
import ConductorDescent.Applications.Folded51At23442
import ConductorDescent.Applications.Folded51At23742
import ConductorDescent.Applications.Folded51At24042
import ConductorDescent.Applications.Folded51At24342
import ConductorDescent.Applications.Folded51At24642
import ConductorDescent.Applications.Folded51At24942
import ConductorDescent.Applications.Folded51At25242
import ConductorDescent.Applications.Folded51At25542
import ConductorDescent.Applications.Folded51At25842
import ConductorDescent.Applications.Folded51At26142
import ConductorDescent.Applications.Folded51At26442
import ConductorDescent.Applications.Folded51At26742
import ConductorDescent.Applications.Folded51At27042
import ConductorDescent.Applications.Folded51At27342
import ConductorDescent.Applications.Folded51At27642
import ConductorDescent.Applications.Folded51At27942
import ConductorDescent.Applications.Folded51At28242
import ConductorDescent.Applications.Folded51At28542
import ConductorDescent.Applications.Folded51At28842

/-!
# The range with 1 lower site out of 5

Combine consecutive blocks covering the 5,544 signed masks with
this common size and distribution.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

theorem range_5_1 : Region 23442 5544 7 1 5 := by
  exact ((((block_5_1_23442.region.join block_5_1_23742.region).join
    (block_5_1_24042.region.join block_5_1_24342.region)).join
    ((block_5_1_24642.region.join block_5_1_24942.region).join
    (block_5_1_25242.region.join
    (block_5_1_25542.region.join block_5_1_25842.region)))).join
    (((block_5_1_26142.region.join block_5_1_26442.region).join
    (block_5_1_26742.region.join
    (block_5_1_27042.region.join block_5_1_27342.region))).join
    ((block_5_1_27642.region.join block_5_1_27942.region).join
    (block_5_1_28242.region.join
    (block_5_1_28542.region.join block_5_1_28842.region)))))

end ConductorDescent.Folded
