module

public import Cyc22EraseLiveTernSheet

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators

private theorem seatD0 : RingRow 3 0 :=
  batch (3,0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatD1 : RingRow 3 1 :=
  batch (3,1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatD2 : RingRow 3 2 :=
  batch (3,2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatD3 : RingRow 3 3 :=
  batch (3,3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatD4 : RingRow 3 4 :=
  batch (3,4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatD5 : RingRow 3 5 :=
  batch (3,5) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatD6 : RingRow 3 6 :=
  batch (3,6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatD7 : RingRow 3 7 :=
  batch (3,7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatD8 : RingRow 3 8 :=
  batch (3,8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatD9 : RingRow 3 9 :=
  batch (3,9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bandD : ∀ j, RingRow 3 j :=
  join_row 3 seatD0 seatD1 seatD2 seatD3 seatD4 seatD5 seatD6 seatD7 seatD8 seatD9

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
