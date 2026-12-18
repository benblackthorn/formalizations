module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0001112

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test09 : accounts (canonical 9) (survivors 9) = true := by decide +kernel

end ConductorDescent.Interval.Prism
