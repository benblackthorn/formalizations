module

public import RFT31FifthStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.TorsionPoint

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- The actual labelled unit-parameter orbit. Both rows use the same time unit;
a reversal comes with inversion. -/
@[expose] def inOrbit (F : Presentation) (X : Point) : Prop :=
  ∃ t : ℂ, ‖t‖ = 1 ∧ ∃ g : Frame, X = view g (F t)

/-- Every letter on both sides of the pair has finite multiplicative order. -/
@[expose] def torsionPair (X : Point) : Prop :=
  ∀ (b : Bool) (j : Time), IsOfFinOrder (X b j)

/-- A point-level assertion: the displayed parameter need not have finite order. -/
@[expose] def points (F : Presentation) : Prop :=
  ∀ X : Point, inOrbit F X → torsionPair X → torsionEnds X

/-- Just the chosen fixed row has finite-order coordinates. -/
@[expose] def shores (F : Presentation) : Prop :=
  ∀ X : Point, inOrbit F X → ∀ b : Bool, (∀ j, IsOfFinOrder (X b j)) →
    (torsionMates (X b)).Finite

/-- Full partner and fibre conditions on the torsion points of an orbit. -/
@[expose] def atMarked (F : Presentation) (ω : ℂ) : Prop :=
  ∀ X : Point, inOrbit F X → torsionPair X → fullEnds ω X

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.TorsionPoint
