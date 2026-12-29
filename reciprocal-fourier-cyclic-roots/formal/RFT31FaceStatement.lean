module

public import RFT31FaceVocabulary
public import RFT31FaceTable
public import RFT31Mod60Statement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint

/-- Both the original presentations and the designated representatives. -/
@[expose] def each (D : Lists) (P : Presentation → Prop) : Prop :=
  (∀ i : Origin, P (supplied D i)) ∧ (∀ j : Target, P (D.circle j))

/-- Scheme conditions for torsion parameters and torsion points in the orbit. -/
@[expose] def opposite (F : Presentation) (ω : ℂ) : Prop :=
  (∀ t, IsOfFinOrder t → schemes ω (F t)) ∧
    ∀ X, inOrbit F X → torsionPair X → schemes ω X

/-- Scheme conditions off twelfth roots for torsion and off a finite set on the circle. -/
@[expose] def outside (ω : ℂ) (F : Presentation) : Prop :=
  (∀ t, IsOfFinOrder t → t ^ 12 ≠ 1 → schemes ω (F t)) ∧
    (∃ E : Set ℂ, E.Finite ∧ ∀ t, ‖t‖ = 1 → t ∉ E → schemes ω (F t))

/-- No historical source is chosen here. The third clause applies after
the table has been bound to actual signed inputs and labelled orbits. -/
@[expose] def circles (ζ : ℂ) (B : Inventory) : Prop :=
  let D := asList (display ζ B)
  each D onOrbit ∧
    ∀ ω : ℂ, IsPrimitiveRoot ω 26 →
      opposite (started 16 D.third) ω ∧ opposite (D.circle D.opposite) ω ∧
      (support ζ B → each D (outside ω))

/-- The all-conductor fixed-shore result. The first two clauses are
unconditional. No claim of a census beyond the specified keys. -/
@[expose] def claim : Prop :=
  ternaryClause ∧ ninthClause ∧
  ∀ ζ : ℂ, IsPrimitiveRoot ζ 60 → ∀ B : Inventory, table B → circles ζ B

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
