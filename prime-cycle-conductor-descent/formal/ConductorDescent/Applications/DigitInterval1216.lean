module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1216 through 1247

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1216 : Solved 1216 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
