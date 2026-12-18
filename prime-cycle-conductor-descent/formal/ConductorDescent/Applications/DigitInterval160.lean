module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 160 through 191

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_160 : Solved 160 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
