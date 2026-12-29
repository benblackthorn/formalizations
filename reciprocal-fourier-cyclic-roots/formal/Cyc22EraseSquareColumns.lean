module

public import Cyc22EraseSplitTags
public import Cyc22SquareLast

public section

/- The index is read from the original two masks. In particular no
   normalized ticket, orbit size, or aggregate cardinality is an input. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical

variable {q : ℂ}

/-- Size of the smaller parity layer of a set. -/
@[expose] def minoritySize (A : Finset G) : ℕ :=
  min (Split.layer A false).card (Split.layer A true).card

/-- Smaller of the two minority sizes in a support pair. -/
@[expose] def wallIndex (p : Finset G × Finset G) : ℕ :=
  min (minoritySize p.1) (minoritySize p.2)

open Cyc22.Rect.Grading.Regular

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
