module

public import ConductorDescent.Applications.DigitOffered

/-!
# Coefficient checks for the remaining arrays

The last three arrays also agree with the direct equations
in every position and every triangular coefficient.
-/

public section

namespace ConductorDescent.DigitCheck

theorem agrees_324_inner : supplies (paired 324 3) 12 3 = true := by decide +kernel

theorem agrees_325 : supplies (paired 325 3) 14 4 = true := by decide +kernel

theorem agrees_326 : supplies (paired 326 0) 14 5 = true := by decide +kernel

end ConductorDescent.DigitCheck
