module

public import Cyc22EraseLiveTernSheet

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators

private theorem seatA0 : RingRow 0 0 :=
  batch (0,0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatA1 : RingRow 0 1 :=
  batch (0,1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatA2 : RingRow 0 2 :=
  batch (0,2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatA3 : RingRow 0 3 :=
  batch (0,3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatA4 : RingRow 0 4 :=
  batch (0,4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatA5 : RingRow 0 5 :=
  batch (0,5) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatA6 : RingRow 0 6 :=
  batch (0,6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatA7 : RingRow 0 7 :=
  batch (0,7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatA8 : RingRow 0 8 :=
  batch (0,8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatA9 : RingRow 0 9 :=
  batch (0,9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bandA : ∀ j, RingRow 0 j :=
  join_row 0 seatA0 seatA1 seatA2 seatA3 seatA4 seatA5 seatA6 seatA7 seatA8 seatA9

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
