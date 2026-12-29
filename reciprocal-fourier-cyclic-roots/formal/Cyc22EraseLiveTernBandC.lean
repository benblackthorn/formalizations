module

public import Cyc22EraseLiveTernSheet

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators

private theorem seatC0 : RingRow 2 0 :=
  batch (2,0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatC1 : RingRow 2 1 :=
  batch (2,1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatC2 : RingRow 2 2 :=
  batch (2,2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatC3 : RingRow 2 3 :=
  batch (2,3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatC4 : RingRow 2 4 :=
  batch (2,4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatC5 : RingRow 2 5 :=
  batch (2,5) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatC6 : RingRow 2 6 :=
  batch (2,6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatC7 : RingRow 2 7 :=
  batch (2,7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatC8 : RingRow 2 8 :=
  batch (2,8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seatC9 : RingRow 2 9 :=
  batch (2,9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bandC : ∀ j, RingRow 2 j :=
  join_row 2 seatC0 seatC1 seatC2 seatC3 seatC4 seatC5 seatC6 seatC7 seatC8 seatC9

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
