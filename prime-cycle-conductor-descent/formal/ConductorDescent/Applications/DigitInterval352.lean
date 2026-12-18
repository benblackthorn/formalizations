module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 352 through 383

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_352 : Solved 352 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
