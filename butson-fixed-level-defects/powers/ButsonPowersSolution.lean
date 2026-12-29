module

public import ButsonFifthStatements
public import ButsonQuinticPrinted
public import ButsonQuinticStatements
public import BHP9PrintedArray
public import BHP9PrintedExactEditionStatement
public import BHP9PrintedStatement
public import BHT1TensorStatement
public import BHP3DisplayStatement
public import BHT4DisplayBoard
public import BHC5CurveRows
public import BHP7PhysicalStatement
public import BHP7QuadraticStatement
public import BHP8ArrayGeometry
public import BHP8ExactClockStatement
public import BHP8ScaleConstants
public import BHFifthRoot
public import BHFixedLevelStatements
public import BHOcticDigits
public import BHPrintedPairStatements
import BHP8ExactClockSolution
import BHP12NumberedSolution
import BHP7PhysicalSolution
import BHP9PrintedSolution

public section

namespace ButsonDefectPowers

/-- Tensoring a real Hadamard matrix of positive order m with the order-six seed gives level
eight and quadratic dephased gap. The choices of m include every power of two. -/
theorem quadraticDirection : BHP7Printed.statement :=
  BHP7Printed.solution

/-- Full defect equivalents for the bare eighth-root powers. Both share equivalents also hold
with one attached Fourier factor at every fixed positive multiple q of eight. The attached
matrix has least level q, including height zero. -/
theorem eighthTensorPowers : BHPrintedPair.P8.ExactClock.claim :=
  BHPrintedPair.P8.ExactClock.answer

/-- Twelfth-root full real equivalent, rational upper order and the relative upper orders
after dephasing and ordinary Fourier-inflated powers. For every fixed positive multiple q of
twelve the inflated ordinary powers have exact level q at every positive height. -/
theorem twelfthRootPair : BHP9.Printed.ExactEdition.claim :=
  BHP9.Printed.ExactEdition.answer

/-- Same order-25 quintic seed, both normalized defect limits, both relative shares and the
maximum limiting absolute gap. -/
theorem quinticProfile : Butson.Quintic.quinticProposition :=
  BHPrintedPair.Transfer.Quintic.Solution.answer

end ButsonDefectPowers
