module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1568 through 1599

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1568 : Solved 1568 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
