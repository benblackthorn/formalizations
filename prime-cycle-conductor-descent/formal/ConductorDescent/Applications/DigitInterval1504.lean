module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1504 through 1535

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1504 : Solved 1504 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
