module

public import Cyc22EraseLiveTernSheet

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators

private theorem seatB0 : RingRow 1 0 :=
  batch (1,0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatB1 : RingRow 1 1 :=
  batch (1,1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatB2 : RingRow 1 2 :=
  batch (1,2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatB3 : RingRow 1 3 :=
  batch (1,3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatB4 : RingRow 1 4 :=
  batch (1,4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatB5 : RingRow 1 5 :=
  batch (1,5) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatB6 : RingRow 1 6 :=
  batch (1,6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatB7 : RingRow 1 7 :=
  batch (1,7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatB8 : RingRow 1 8 :=
  batch (1,8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatB9 : RingRow 1 9 :=
  batch (1,9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bandB : ∀ j, RingRow 1 j :=
  join_row 1 seatB0 seatB1 seatB2 seatB3 seatB4 seatB5 seatB6 seatB7 seatB8 seatB9

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
