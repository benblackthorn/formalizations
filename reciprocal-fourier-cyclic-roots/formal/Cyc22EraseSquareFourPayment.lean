module

public import Cyc22LiveTurn
public import Cyc22EraseSquareColumns

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open scoped Classical

/-- Ordered pair of supports on the twenty-two point grid. -/
abbrev Point := @Cyc22.LengthInterface.Boundary.Pair

/-- Cardinality of the intersection of the two parity layers. -/
@[expose] def doubled (A : Finset G) : ℕ :=
  (Split.layer A false ∩ Split.layer A true).card

/-- Return the repeats in width order, never by sorting the repeats.
    The tie and all other splits get a value outside the address grid. -/
@[expose] def assignment (p : Point) : ℕ × ℕ :=
  if minoritySize p.1 = 4 ∧ minoritySize p.2 = 5 then (doubled p.1, doubled p.2)
  else if minoritySize p.2 = 4 ∧ minoritySize p.1 = 5 then (doubled p.2, doubled p.1)
  else (5, 5)

open Cyc22.Rect.Grading.Regular

/-- Moving or stationary pairs on the fourth wall. -/
@[expose] def original (q : ℂ) (live : Bool) : Finset Point :=
  (if live then moving q else stationary q).filter (fun p => wallIndex p = 4)

variable {q : ℂ} {live : Bool}

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
