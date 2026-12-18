module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 64 through 95

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_64 : Solved 64 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
