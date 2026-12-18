module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1024 through 1055

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1024 : Solved 1024 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
