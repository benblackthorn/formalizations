module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 128 through 159

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_128 : Solved 128 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
