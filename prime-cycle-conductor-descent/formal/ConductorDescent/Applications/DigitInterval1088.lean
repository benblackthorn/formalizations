module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1088 through 1119

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1088 : Solved 1088 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
