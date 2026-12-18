module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2336 through 2367

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2336 : Solved 2336 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
