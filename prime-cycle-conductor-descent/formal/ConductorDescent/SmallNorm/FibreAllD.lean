module

import ConductorDescent.SmallNorm.FibreDPositiveBase
import ConductorDescent.SmallNorm.FibreDPositiveOne
import ConductorDescent.SmallNorm.FibreDPositiveDouble
import ConductorDescent.SmallNorm.FibreDPositiveSplit
import ConductorDescent.SmallNorm.FibreDPositiveSingle
import ConductorDescent.SmallNorm.FibreDPositiveMixed
import ConductorDescent.SmallNorm.FibreDPositiveAll
import ConductorDescent.SmallNorm.FibreDThirdBase
import ConductorDescent.SmallNorm.FibreDThirdForward
import ConductorDescent.SmallNorm.FibreDThirdBackward
import ConductorDescent.SmallNorm.FibreDThirdOne
import ConductorDescent.SmallNorm.FibreDThirdSplitA
public import ConductorDescent.SmallNorm.FibreDThirdSplitB
import ConductorDescent.SmallNorm.FibreDThirdSingle
import ConductorDescent.SmallNorm.FibreDThirdDouble
import ConductorDescent.SmallNorm.FibreDThirdSeparate
import ConductorDescent.SmallNorm.FibreDFifthOne
import ConductorDescent.SmallNorm.FibreDFifthSplit

/-!
# All projected inventories in dihedral time
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passesD (i : Fin 18) : check (seed i) true = true := by
  fin_cases i
  · exact fullD0
  · exact fullD1
  · exact fullD2
  · exact fullD3
  · exact fullD4
  · exact fullD5
  · exact fullD6
  · exact fullD7
  · exact fullD8
  · exact fullD9
  · exact fullD10
  · exact fullD11
  · exact fullD12
  · exact fullD13
  · exact fullD14
  · exact fullD15
  · exact fullD16
  · exact fullD17

end ConductorDescent.SmallNorm.Time.Ten.Fibre
