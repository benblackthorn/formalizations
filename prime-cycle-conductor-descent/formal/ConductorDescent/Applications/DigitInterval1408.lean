module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1408 through 1439

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1408 : Solved 1408 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
