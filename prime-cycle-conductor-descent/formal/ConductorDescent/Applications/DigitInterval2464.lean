module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2464 through 2495

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2464 : Solved 2464 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
