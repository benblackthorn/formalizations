module

import ConductorDescent.SmallNorm.SeptDPositiveBase
import ConductorDescent.SmallNorm.SeptDPositiveOne
import ConductorDescent.SmallNorm.SeptDPositiveDouble
import ConductorDescent.SmallNorm.SeptDPositiveSplit
import ConductorDescent.SmallNorm.SeptDPositiveSingle
import ConductorDescent.SmallNorm.SeptDPositiveMixed
import ConductorDescent.SmallNorm.SeptDPositiveAll
import ConductorDescent.SmallNorm.SeptDThirdBase
import ConductorDescent.SmallNorm.SeptDThirdForward
import ConductorDescent.SmallNorm.SeptDThirdBackward
import ConductorDescent.SmallNorm.SeptDThirdOne
import ConductorDescent.SmallNorm.SeptDThirdSplitA
public import ConductorDescent.SmallNorm.SeptDThirdSplitB
import ConductorDescent.SmallNorm.SeptDThirdSingle
import ConductorDescent.SmallNorm.SeptDThirdDouble
import ConductorDescent.SmallNorm.SeptDThirdSeparate
import ConductorDescent.SmallNorm.SeptDFifthOne
import ConductorDescent.SmallNorm.SeptDFifthSplit

/-!
# All projected inventories under the seventh-root test in dihedral time
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem successD (i : Fin 18) : checkAll true i = true := by
  fin_cases i
  · exact entireD0
  · exact entireD1
  · exact entireD2
  · exact entireD3
  · exact entireD4
  · exact entireD5
  · exact entireD6
  · exact entireD7
  · exact entireD8
  · exact entireD9
  · exact entireD10
  · exact entireD11
  · exact entireD12
  · exact entireD13
  · exact entireD14
  · exact entireD15
  · exact entireD16
  · exact entireD17

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
