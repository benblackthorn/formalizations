module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 576 through 607

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_576 : Solved 576 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
