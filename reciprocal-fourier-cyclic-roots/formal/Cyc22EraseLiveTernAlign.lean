module

public import Cyc22EraseLiveTernSeat

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (layer width smallBit)
open Deck (face complete Fields repeats retained)

variable {q : ℂ} {X Y : Finset G}

/-- Five odd positions with three paired keys, normalized unpaired keys and row moment. -/
structure Aligned (U : Finset G) : Prop where
  short : (layer U true).card = 5
  three : (Split.paired U).card = 3
  middle : small U true = {1,10}
  constraint : RowMoment (layer U true) (layer Uᶜ false)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
