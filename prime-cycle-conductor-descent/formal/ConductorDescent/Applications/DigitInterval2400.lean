module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2400 through 2431

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2400 : Solved 2400 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
