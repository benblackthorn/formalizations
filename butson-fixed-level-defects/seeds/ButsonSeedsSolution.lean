module

public import BHT10InversionStatement
public import BHT10NamedInputs
public import BHT10NumberedStatement
public import BHP3DisplayStatement
public import BHT4DisplayBoard
public import BHT4DisplayGroups
public import BHT4DisplayStatement
public import BHC5CurveRows
public import BHC5DisplayStatement
public import BHP6DitaStatement
public import BHP8ScaleConstants
import BHT10NumberedSolution
import BHP3DisplaySolution
import BHT4DisplaySolution
import BHC5DisplaySolution
import BHP6DitaSolution

public section

namespace ButsonDefectSeeds

/-- Physical seed and its tensor square: ordered dephased pairs, Gram-inclusive least levels
five, and order 100 of the square. -/
theorem isolatedSeedSquare : BHP3Printed.statement :=
  BHP3Printed.solution

/-- Both dephased seed tower asymptotic equivalents, dimension bounds, rational share and gap
estimates, and exact level five at positive heights. -/
theorem fifthTensorTower : BHT4Printed.statement :=
  BHT4Printed.solution

/-- Fourier inflation at a positive multiple of five, physical least level and fixed-q share
with the common coefficient divided by a positive divisor of q. -/
theorem fourierInflation : BHC5Printed.statement :=
  BHC5Printed.answer

/-- Physical Diţă family: real dephased defect four on the unit circle, with the two specified
torsion cases for the rational defect. -/
theorem ditaDefects : BHP6.Dita.statement :=
  BHP6.Dita.solution

/-- Prime-inversion family for p at least five: physical Butson data, dimensions, lower gap
and both distinctions at p=5. -/
theorem defectInversion : BHT10Inversion.Examples.claim :=
  BHT10Inversion.Examples.Solution.answer

end ButsonDefectSeeds
