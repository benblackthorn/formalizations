module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1376 through 1399

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1376 : Solved 1376 24 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
