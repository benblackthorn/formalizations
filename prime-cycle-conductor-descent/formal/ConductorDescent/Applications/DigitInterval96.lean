module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 96 through 127

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_96 : Solved 96 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
