module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 768 through 799

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_768 : Solved 768 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
