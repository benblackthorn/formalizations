module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1184 through 1215

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1184 : Solved 1184 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
