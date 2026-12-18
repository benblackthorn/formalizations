module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1120 through 1151

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1120 : Solved 1120 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
