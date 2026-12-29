module

public import BHT11AmplifyStatement
public import BHT11FifthGapStatement
public import BHT11LevelsStatement
public import BHT11PrescribedStatements
public import BHMainRelativeStatement
public import BHT1TensorStatement
public import BHP2FiniteStatement
public import BHC5CurveRows
public import BHFifthRoot
import BHMainRelativeSolution
import BHP2FiniteSolution
import BHT1TensorSolution
import BHT11PrescribedDirect

public section

namespace ButsonDefectLevel

/-- Infimum of full and dephased rational/real defect ratios by exact level, with the
level-one exception and arbitrarily small straight-span share at every nonexceptional level.
-/
theorem fixedLevelInfima : BHMainRelative.claim :=
  BHMainRelative.Solution.answer

/-- Paired tensor index law, asymptotics and equality, plus the finite-determinant ordinary
tensor law; compare constants within their appropriate towers. -/
theorem tensorIndexLaw : BHT1TensorStatement.claim :=
  BHT1TensorStatement.Solution.answer

/-- At each specified level and its positive multiples, the unit criterion, prime at least
five branch, and level-nine branch realize a vanishing ratio with both phase groups finite. -/
theorem alternatingGroupConstruction : BHP2Finite.Printed.claim :=
  BHP2Finite.Printed.Solution.answer

/-- Equality over the exceptional alphabets, prescribed prime tower orders, the seed lower
bound and existence of an order-25 fifth-root matrix with the stated dephased defects and
product gap. -/
theorem leastAlphabet : BHT11Prescribed.claim :=
  BHT11Prescribed.Direct.answer

end ButsonDefectLevel
