module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 448 through 479

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_448 : Solved 448 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
