module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2112 through 2143

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2112 : Solved 2112 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
