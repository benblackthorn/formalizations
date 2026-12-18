module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2304 through 2335

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2304 : Solved 2304 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
