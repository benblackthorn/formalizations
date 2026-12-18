module

public import ConductorDescent.Applications.FoldedRegion
import ConductorDescent.Applications.Folded50At23442
import ConductorDescent.Applications.Folded50At27042

/-!
# The range with 0 lower sites out of 5

Combine consecutive blocks covering the 5,544 signed masks with
this common size and distribution.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

theorem range_5_0 : Region 23442 5544 7 0 5 := by
  exact (block_5_0_23442.region.join block_5_0_27042.region)

end ConductorDescent.Folded
