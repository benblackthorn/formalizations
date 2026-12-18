module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1152 through 1183

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1152 : Solved 1152 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
