module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2432 through 2463

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2432 : Solved 2432 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
