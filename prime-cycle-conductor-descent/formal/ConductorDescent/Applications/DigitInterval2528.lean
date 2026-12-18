module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2528 through 2559

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2528 : Solved 2528 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
