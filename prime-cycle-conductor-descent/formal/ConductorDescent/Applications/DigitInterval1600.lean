module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1600 through 1631

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1600 : Solved 1600 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
