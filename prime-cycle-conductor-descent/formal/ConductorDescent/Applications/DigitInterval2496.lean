module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2496 through 2527

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2496 : Solved 2496 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
