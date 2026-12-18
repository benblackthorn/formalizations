module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1760 through 1791

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1760 : Solved 1760 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
