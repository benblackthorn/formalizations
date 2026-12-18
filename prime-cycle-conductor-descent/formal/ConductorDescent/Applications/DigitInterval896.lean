module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 896 through 927

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_896 : Solved 896 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
