module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1824 through 1855

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1824 : Solved 1824 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
