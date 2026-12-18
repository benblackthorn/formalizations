module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1664 through 1695

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1664 : Solved 1664 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
