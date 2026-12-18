module

public import ConductorDescent.Applications.FoldedRegion
import ConductorDescent.Applications.Folded52At23442
import ConductorDescent.Applications.Folded52At23542
import ConductorDescent.Applications.Folded52At23642
import ConductorDescent.Applications.Folded52At23742
import ConductorDescent.Applications.Folded52At23842
import ConductorDescent.Applications.Folded52At23942
import ConductorDescent.Applications.Folded52At24042
import ConductorDescent.Applications.Folded52At24142
import ConductorDescent.Applications.Folded52At24242
import ConductorDescent.Applications.Folded52At24342
import ConductorDescent.Applications.Folded52At24442
import ConductorDescent.Applications.Folded52At24542
import ConductorDescent.Applications.Folded52At24642
import ConductorDescent.Applications.Folded52At24742
import ConductorDescent.Applications.Folded52At24842
import ConductorDescent.Applications.Folded52At24942
import ConductorDescent.Applications.Folded52At25042
import ConductorDescent.Applications.Folded52At25142
import ConductorDescent.Applications.Folded52At25242
import ConductorDescent.Applications.Folded52At25342
import ConductorDescent.Applications.Folded52At25442
import ConductorDescent.Applications.Folded52At25542
import ConductorDescent.Applications.Folded52At25642
import ConductorDescent.Applications.Folded52At25742
import ConductorDescent.Applications.Folded52At25842
import ConductorDescent.Applications.Folded52At25942
import ConductorDescent.Applications.Folded52At26042
import ConductorDescent.Applications.Folded52At26142
import ConductorDescent.Applications.Folded52At26242
import ConductorDescent.Applications.Folded52At26342
import ConductorDescent.Applications.Folded52At26442
import ConductorDescent.Applications.Folded52At26542
import ConductorDescent.Applications.Folded52At26642
import ConductorDescent.Applications.Folded52At26742
import ConductorDescent.Applications.Folded52At26842
import ConductorDescent.Applications.Folded52At26942
import ConductorDescent.Applications.Folded52At27042
import ConductorDescent.Applications.Folded52At27142
import ConductorDescent.Applications.Folded52At27242
import ConductorDescent.Applications.Folded52At27342
import ConductorDescent.Applications.Folded52At27442
import ConductorDescent.Applications.Folded52At27542
import ConductorDescent.Applications.Folded52At27642
import ConductorDescent.Applications.Folded52At27742
import ConductorDescent.Applications.Folded52At27842
import ConductorDescent.Applications.Folded52At27942
import ConductorDescent.Applications.Folded52At28042
import ConductorDescent.Applications.Folded52At28142
import ConductorDescent.Applications.Folded52At28242
import ConductorDescent.Applications.Folded52At28342
import ConductorDescent.Applications.Folded52At28442
import ConductorDescent.Applications.Folded52At28542
import ConductorDescent.Applications.Folded52At28642
import ConductorDescent.Applications.Folded52At28742
import ConductorDescent.Applications.Folded52At28842
import ConductorDescent.Applications.Folded52At28942

/-!
# The range with 2 lower sites out of 5

Combine consecutive blocks covering the 5,544 signed masks with
this common size and distribution.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

theorem range_5_2 : Region 23442 5544 7 2 5 := by
  exact (((((block_5_2_23442.region.join
    (block_5_2_23542.region.join block_5_2_23642.region)).join
    ((block_5_2_23742.region.join block_5_2_23842.region).join
    (block_5_2_23942.region.join block_5_2_24042.region))).join
    ((block_5_2_24142.region.join
    (block_5_2_24242.region.join block_5_2_24342.region)).join
    ((block_5_2_24442.region.join block_5_2_24542.region).join
    (block_5_2_24642.region.join block_5_2_24742.region)))).join
    (((block_5_2_24842.region.join
    (block_5_2_24942.region.join block_5_2_25042.region)).join
    ((block_5_2_25142.region.join block_5_2_25242.region).join
    (block_5_2_25342.region.join block_5_2_25442.region))).join
    ((block_5_2_25542.region.join
    (block_5_2_25642.region.join block_5_2_25742.region)).join
    ((block_5_2_25842.region.join block_5_2_25942.region).join
    (block_5_2_26042.region.join block_5_2_26142.region))))).join
    ((((block_5_2_26242.region.join
    (block_5_2_26342.region.join block_5_2_26442.region)).join
    ((block_5_2_26542.region.join block_5_2_26642.region).join
    (block_5_2_26742.region.join block_5_2_26842.region))).join
    ((block_5_2_26942.region.join
    (block_5_2_27042.region.join block_5_2_27142.region)).join
    ((block_5_2_27242.region.join block_5_2_27342.region).join
    (block_5_2_27442.region.join block_5_2_27542.region)))).join
    (((block_5_2_27642.region.join
    (block_5_2_27742.region.join block_5_2_27842.region)).join
    ((block_5_2_27942.region.join block_5_2_28042.region).join
    (block_5_2_28142.region.join block_5_2_28242.region))).join
    ((block_5_2_28342.region.join
    (block_5_2_28442.region.join block_5_2_28542.region)).join
    ((block_5_2_28642.region.join block_5_2_28742.region).join
    (block_5_2_28842.region.join block_5_2_28942.region))))))

end ConductorDescent.Folded
