module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1984 through 2015

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1984 : Solved 1984 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
