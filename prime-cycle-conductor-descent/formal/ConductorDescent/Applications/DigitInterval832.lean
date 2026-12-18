module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 832 through 863

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_832 : Solved 832 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
