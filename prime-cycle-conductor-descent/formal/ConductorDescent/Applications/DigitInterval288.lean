module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 288 through 319

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_288 : Solved 288 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
