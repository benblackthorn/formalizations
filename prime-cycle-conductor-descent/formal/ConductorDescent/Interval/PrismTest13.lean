module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0001221

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test13 : accounts (canonical 13) (survivors 13) = true := by decide +kernel

end ConductorDescent.Interval.Prism
