module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 2272 through 2303

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_2272 : Solved 2272 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
