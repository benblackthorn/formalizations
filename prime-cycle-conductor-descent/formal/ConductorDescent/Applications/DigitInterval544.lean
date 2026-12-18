module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 544 through 575

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_544 : Solved 544 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
