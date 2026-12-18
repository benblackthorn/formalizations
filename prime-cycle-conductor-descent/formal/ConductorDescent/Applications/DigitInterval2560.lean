module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2560 through 2591

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2560 : Solved 2560 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
