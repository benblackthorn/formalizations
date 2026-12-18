module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1536 through 1567

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1536 : Solved 1536 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
