module

public import ConductorDescent.Applications.FoldedRegion
import ConductorDescent.Applications.Folded10At68549
import ConductorDescent.Applications.Folded10At93549
import ConductorDescent.Applications.Folded10At118549

/-!
# The range with 0 lower sites out of 1

Combine consecutive blocks covering the 55,440 signed masks with
this common size and distribution.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

theorem range_1_0 : Region 68549 55440 3 0 1 := by
  exact (block_1_0_68549.region.join
    (block_1_0_93549.region.join block_1_0_118549.region))

end ConductorDescent.Folded
