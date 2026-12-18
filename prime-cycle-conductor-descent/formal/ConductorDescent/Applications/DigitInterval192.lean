module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 192 through 223

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_192 : Solved 192 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
