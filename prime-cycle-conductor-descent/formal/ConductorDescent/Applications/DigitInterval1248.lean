module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1248 through 1279

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1248 : Solved 1248 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
