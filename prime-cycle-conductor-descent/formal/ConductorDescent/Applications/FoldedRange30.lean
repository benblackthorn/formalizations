module

public import ConductorDescent.Applications.FoldedRegion
import ConductorDescent.Applications.Folded30At29523
import ConductorDescent.Applications.Folded30At37023
import ConductorDescent.Applications.Folded30At44523
import ConductorDescent.Applications.Folded30At52023
import ConductorDescent.Applications.Folded30At59523
import ConductorDescent.Applications.Folded30At67023

/-!
# The range with 0 lower sites out of 3

Combine consecutive blocks covering the 38,808 signed masks with
this common size and distribution.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

theorem range_3_0 : Region 29523 38808 5 0 3 := by
  exact ((block_3_0_29523.region.join
    (block_3_0_37023.region.join block_3_0_44523.region)).join
    (block_3_0_52023.region.join
    (block_3_0_59523.region.join block_3_0_67023.region)))

end ConductorDescent.Folded
