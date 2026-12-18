module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2240 through 2271

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2240 : Solved 2240 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
