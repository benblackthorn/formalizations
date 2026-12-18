module

public import ConductorDescent.Interval.ShapeAudit

/-!
# Window and incidence checks at the primes 11, 13, 17, 19

For each ordered residue pair and each of the five arrangements,
verify the sufficient lifting test or one of the obstructions.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

theorem checked11 (w : Layout) : all w 11 := by
  rcases w with (_ | _) | (_ | (_ | _)) <;> decide +kernel

theorem checked13 (w : Layout) : all w 13 := by
  rcases w with (_ | _) | (_ | (_ | _)) <;> decide +kernel

theorem checked17 (w : Layout) : all w 17 := by
  rcases w with (_ | _) | (_ | (_ | _)) <;> decide +kernel

theorem checked19 (w : Layout) : all w 19 := by
  rcases w with (_ | _) | (_ | (_ | _)) <;> decide +kernel

end ConductorDescent.Interval.Shape
