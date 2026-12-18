module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 384 through 415

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_384 : Solved 384 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
