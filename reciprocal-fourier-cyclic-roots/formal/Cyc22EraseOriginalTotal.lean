module

public import Cyc22EraseOriginalReceipt

public section

/- Two different uses of the same original pair (I,J):
   ordered rank sum  (J,Iᶜ) ; boundary roster (I,−Jᶜ).
   Only the former has the exterior minus of the Euler sum. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped BigOperators Classical

theorem counts (I : Finset G) : I.card + (Iᶜ).card = 22 := by
  have hg : Fintype.card G = 22 := ZMod.card 22
  have bound := Finset.card_le_card (Finset.subset_univ I)
  rw [Finset.card_univ,hg] at bound
  rw [Finset.card_compl,hg,Nat.add_comm]
  exact Nat.sub_add_cancel bound

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
