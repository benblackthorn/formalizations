module

public import BHSecantPhysicalStatement
public import BHTranspositionStatement

/-! The two marked formulae concern the literal order-p² arrays.
The exceptional block sits in the outer row indexed by zero. -/

public section

namespace Butson.Secant

open Equiv SheetMeasure.CurveRows BHT10Inversion

/-- The exact dimensions after fixing both axes for inversion and for a single swap. -/
@[expose] def MarkedExamples : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    defects (matrix (Equiv.inv (ZMod p))) (0, 0) =
      (4 * (p - 1)^2, 2 * p * (p - 1)) ∧
    defects (matrix (swap (0 : ZMod p) 1)) (0, 0) =
      ((p - 1) * (p ^ 2 - 4 * p + 11), (p - 1) * (gamma (p - 1) + 2))

end Butson.Secant
