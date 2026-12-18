module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1888 through 1919

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1888 : Solved 1888 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
