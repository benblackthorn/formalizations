module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1312 through 1343

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1312 : Solved 1312 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
