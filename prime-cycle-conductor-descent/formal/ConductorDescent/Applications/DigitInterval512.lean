module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 512 through 543

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_512 : Solved 512 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
