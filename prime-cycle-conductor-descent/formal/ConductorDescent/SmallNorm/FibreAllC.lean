module

import ConductorDescent.SmallNorm.FibreCPositiveBase
import ConductorDescent.SmallNorm.FibreCPositiveOne
import ConductorDescent.SmallNorm.FibreCPositiveDouble
import ConductorDescent.SmallNorm.FibreCPositiveSplit
import ConductorDescent.SmallNorm.FibreCPositiveSingle
import ConductorDescent.SmallNorm.FibreCPositiveMixed
import ConductorDescent.SmallNorm.FibreCPositiveAll
import ConductorDescent.SmallNorm.FibreCThirdBase
import ConductorDescent.SmallNorm.FibreCThirdForward
import ConductorDescent.SmallNorm.FibreCThirdBackward
import ConductorDescent.SmallNorm.FibreCThirdOne
import ConductorDescent.SmallNorm.FibreCThirdSplitA
public import ConductorDescent.SmallNorm.FibreCThirdSplitB
import ConductorDescent.SmallNorm.FibreCThirdSingle
import ConductorDescent.SmallNorm.FibreCThirdDouble
import ConductorDescent.SmallNorm.FibreCThirdSeparate
import ConductorDescent.SmallNorm.FibreCFifthOne
import ConductorDescent.SmallNorm.FibreCFifthSplit

/-!
# All projected inventories in cyclic time
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passesC (i : Fin 18) : check (seed i) false = true := by
  fin_cases i
  · exact fullC0
  · exact fullC1
  · exact fullC2
  · exact fullC3
  · exact fullC4
  · exact fullC5
  · exact fullC6
  · exact fullC7
  · exact fullC8
  · exact fullC9
  · exact fullC10
  · exact fullC11
  · exact fullC12
  · exact fullC13
  · exact fullC14
  · exact fullC15
  · exact fullC16
  · exact fullC17

end ConductorDescent.SmallNorm.Time.Ten.Fibre
