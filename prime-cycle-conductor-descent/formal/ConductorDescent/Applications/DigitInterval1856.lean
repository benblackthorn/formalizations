module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1856 through 1887

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1856 : Solved 1856 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
