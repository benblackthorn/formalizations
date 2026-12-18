module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1920 through 1951

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1920 : Solved 1920 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
