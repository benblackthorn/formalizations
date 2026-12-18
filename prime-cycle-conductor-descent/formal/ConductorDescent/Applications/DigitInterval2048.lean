module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2048 through 2079

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2048 : Solved 2048 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
