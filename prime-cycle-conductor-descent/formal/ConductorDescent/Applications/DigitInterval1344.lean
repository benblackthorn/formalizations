module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1344 through 1375

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1344 : Solved 1344 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
