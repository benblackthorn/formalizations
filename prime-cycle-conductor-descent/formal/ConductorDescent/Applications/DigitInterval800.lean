module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 800 through 831

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_800 : Solved 800 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
