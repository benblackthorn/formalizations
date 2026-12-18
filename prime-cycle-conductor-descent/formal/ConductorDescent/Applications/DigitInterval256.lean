module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 256 through 287

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_256 : Solved 256 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
