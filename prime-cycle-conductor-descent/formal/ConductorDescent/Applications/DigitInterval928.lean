module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 928 through 959

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_928 : Solved 928 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
