module

public import ConductorDescent.Applications.FoldedRegion
import ConductorDescent.Applications.Folded31At29523
import ConductorDescent.Applications.Folded31At31023
import ConductorDescent.Applications.Folded31At32523
import ConductorDescent.Applications.Folded31At34023
import ConductorDescent.Applications.Folded31At35523
import ConductorDescent.Applications.Folded31At37023
import ConductorDescent.Applications.Folded31At38523
import ConductorDescent.Applications.Folded31At40023
import ConductorDescent.Applications.Folded31At41523
import ConductorDescent.Applications.Folded31At43023
import ConductorDescent.Applications.Folded31At44523
import ConductorDescent.Applications.Folded31At46023
import ConductorDescent.Applications.Folded31At47523
import ConductorDescent.Applications.Folded31At49023
import ConductorDescent.Applications.Folded31At50523
import ConductorDescent.Applications.Folded31At52023
import ConductorDescent.Applications.Folded31At53523
import ConductorDescent.Applications.Folded31At55023
import ConductorDescent.Applications.Folded31At56523
import ConductorDescent.Applications.Folded31At58023
import ConductorDescent.Applications.Folded31At59523
import ConductorDescent.Applications.Folded31At61023
import ConductorDescent.Applications.Folded31At62523
import ConductorDescent.Applications.Folded31At64023
import ConductorDescent.Applications.Folded31At65523
import ConductorDescent.Applications.Folded31At67023

/-!
# The range with 1 lower site out of 3

Combine consecutive blocks covering the 38,808 signed masks with
this common size and distribution.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

theorem range_3_1 : Region 29523 38808 5 1 3 := by
  exact ((((block_3_1_29523.region.join
    (block_3_1_31023.region.join block_3_1_32523.region)).join
    (block_3_1_34023.region.join
    (block_3_1_35523.region.join block_3_1_37023.region))).join
    ((block_3_1_38523.region.join
    (block_3_1_40023.region.join block_3_1_41523.region)).join
    ((block_3_1_43023.region.join block_3_1_44523.region).join
    (block_3_1_46023.region.join block_3_1_47523.region)))).join
    (((block_3_1_49023.region.join
    (block_3_1_50523.region.join block_3_1_52023.region)).join
    (block_3_1_53523.region.join
    (block_3_1_55023.region.join block_3_1_56523.region))).join
    ((block_3_1_58023.region.join
    (block_3_1_59523.region.join block_3_1_61023.region)).join
    ((block_3_1_62523.region.join block_3_1_64023.region).join
    (block_3_1_65523.region.join block_3_1_67023.region)))))

end ConductorDescent.Folded
