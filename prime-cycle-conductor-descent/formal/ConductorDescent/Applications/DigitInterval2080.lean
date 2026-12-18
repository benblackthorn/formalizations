module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2080 through 2111

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2080 : Solved 2080 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
