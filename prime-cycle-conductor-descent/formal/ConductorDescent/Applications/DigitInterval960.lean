module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 960 through 991

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_960 : Solved 960 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
