module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1472 through 1503

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1472 : Solved 1472 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
