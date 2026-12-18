module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 672 through 703

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_672 : Solved 672 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
