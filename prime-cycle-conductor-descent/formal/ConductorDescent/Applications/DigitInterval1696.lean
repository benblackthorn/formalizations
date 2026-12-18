module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1696 through 1727

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1696 : Solved 1696 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
