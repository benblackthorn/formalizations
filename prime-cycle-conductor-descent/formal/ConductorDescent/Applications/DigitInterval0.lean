module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 0 through 31

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_0 : Solved 0 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
