module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 992 through 1023

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_992 : Solved 992 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
