module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 224 through 255

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_224 : Solved 224 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
