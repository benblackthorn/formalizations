module

public import ConductorDescent.Interval.PrismMixed

/-!
# Four cases with populations five and eight

Each comparison uses 216 words on the first row
and six on the second row.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

theorem case058015 : reject (0,5,8) (0,1,5) = true := by decide +kernel

theorem case058051 : reject (0,5,8) (0,5,1) = true := by decide +kernel

theorem case085015 : reject (0,8,5) (0,1,5) = true := by decide +kernel

theorem case085051 : reject (0,8,5) (0,5,1) = true := by decide +kernel

end ConductorDescent.Interval.Prism
