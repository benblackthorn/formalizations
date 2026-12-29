module

public import Cyc22SquareKeelHarborWaveGeometry
public import Cyc22SquareKeelHarborShortGeometry
public import Cyc22FixtureFiveJoin

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Key zero has two different physical labels: 0 and 11. -/
theorem place_eq : ∀ (b : Bool) (t : Key),
    Cover.Moment.place b t = label b t := by decide

theorem named_sheet (L : Shore) (b : Bool) (t : Key) :
    t ∈ Cover.Moment.sheet L b ↔ label b t ∈ L := by
  rw [Cover.Moment.sheet_mem, place_eq]

theorem layers {L : Shore} {b : Bool} {X Y : Finset Key}
    (p : presents L b X Y) :
    Cover.Moment.sheet L b = X ∧ Cover.Moment.sheet L (!b) = Y := by
  constructor
  · ext t
    rw [named_sheet]
    have h := p false t
    cases b <;> exact h
  · ext t
    rw [named_sheet]
    have h := p true t
    cases b <;> exact h

end Keel

end Regular

end Grading

end Cyc22.Rect
