module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1280 through 1311

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1280 : Solved 1280 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
