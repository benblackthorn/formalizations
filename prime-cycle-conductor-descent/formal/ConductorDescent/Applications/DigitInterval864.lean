module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 864 through 895

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_864 : Solved 864 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
