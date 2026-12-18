module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 480 through 511

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_480 : Solved 480 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
