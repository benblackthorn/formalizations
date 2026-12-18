module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1056 through 1087

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1056 : Solved 1056 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
