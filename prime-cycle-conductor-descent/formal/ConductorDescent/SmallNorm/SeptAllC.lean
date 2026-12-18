module

import ConductorDescent.SmallNorm.SeptCPositiveBase
import ConductorDescent.SmallNorm.SeptCPositiveOne
import ConductorDescent.SmallNorm.SeptCPositiveDouble
import ConductorDescent.SmallNorm.SeptCPositiveSplit
import ConductorDescent.SmallNorm.SeptCPositiveSingle
import ConductorDescent.SmallNorm.SeptCPositiveMixed
import ConductorDescent.SmallNorm.SeptCPositiveAll
import ConductorDescent.SmallNorm.SeptCThirdBase
import ConductorDescent.SmallNorm.SeptCThirdForward
import ConductorDescent.SmallNorm.SeptCThirdBackward
import ConductorDescent.SmallNorm.SeptCThirdOne
import ConductorDescent.SmallNorm.SeptCThirdSplitA
public import ConductorDescent.SmallNorm.SeptCThirdSplitB
import ConductorDescent.SmallNorm.SeptCThirdSingle
import ConductorDescent.SmallNorm.SeptCThirdDouble
import ConductorDescent.SmallNorm.SeptCThirdSeparate
import ConductorDescent.SmallNorm.SeptCFifthOne
import ConductorDescent.SmallNorm.SeptCFifthSplit

/-!
# All projected inventories under the seventh-root test in cyclic time
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem successC (i : Fin 18) : checkAll false i = true := by
  fin_cases i
  · exact entireC0
  · exact entireC1
  · exact entireC2
  · exact entireC3
  · exact entireC4
  · exact entireC5
  · exact entireC6
  · exact entireC7
  · exact entireC8
  · exact entireC9
  · exact entireC10
  · exact entireC11
  · exact entireC12
  · exact entireC13
  · exact entireC14
  · exact entireC15
  · exact entireC16
  · exact entireC17

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
