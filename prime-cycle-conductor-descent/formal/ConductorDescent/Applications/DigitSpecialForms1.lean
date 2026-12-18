module

public import ConductorDescent.Applications.DigitAdapted

/-!
# Coefficient checks at masks 175 and 324

For the mixed orientations at 324, check every proposed
coefficient against the basis with the seven added differences.
-/

public section

namespace ConductorDescent.DigitCheck

theorem agrees_175 : supplies (paired 175 0) 15 0 = true := by decide +kernel

theorem agrees_324_outer : supplies (paired 324 0) 14 1 = true := by decide +kernel

theorem agrees_324_mixed : supplies19 (mixed 324) 2 = true := by decide +kernel

end ConductorDescent.DigitCheck
