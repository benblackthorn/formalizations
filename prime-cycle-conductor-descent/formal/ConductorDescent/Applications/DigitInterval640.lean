module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 640 through 671

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_640 : Solved 640 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
