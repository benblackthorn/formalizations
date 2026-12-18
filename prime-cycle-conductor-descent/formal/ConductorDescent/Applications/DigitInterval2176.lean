module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2176 through 2207

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2176 : Solved 2176 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
