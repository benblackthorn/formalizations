module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1632 through 1663

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1632 : Solved 1632 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
