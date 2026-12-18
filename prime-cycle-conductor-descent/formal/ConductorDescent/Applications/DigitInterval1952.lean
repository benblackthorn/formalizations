module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1952 through 1983

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1952 : Solved 1952 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
