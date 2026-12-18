module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 32 through 63

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_32 : Solved 32 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
