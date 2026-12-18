module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1792 through 1823

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1792 : Solved 1792 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
