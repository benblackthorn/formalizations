module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1440 through 1471

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1440 : Solved 1440 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
