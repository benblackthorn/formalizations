module

public import Cyc22EraseLiveTwinPanel

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators

private theorem cost1_0_0 : Panel (1,0) 0 :=
  assemble (1,0) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost1_1_0 : Panel (1,1) 0 :=
  assemble (1,1) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost1_2_0 : Panel (1,2) 0 :=
  assemble (1,2) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem centered1 : ∀ j, Panel (1,j) 0 :=
  partitions 1 cost1_0_0 cost1_1_0 cost1_2_0

private theorem cost2_0_0 : Panel (2,0) 0 :=
  assemble (2,0) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost2_1_0 : Panel (2,1) 0 :=
  assemble (2,1) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost2_2_0 : Panel (2,2) 0 :=
  assemble (2,2) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem centered2 : ∀ j, Panel (2,j) 0 :=
  partitions 2 cost2_0_0 cost2_1_0 cost2_2_0

private theorem cost3_0_0 : Panel (3,0) 0 :=
  assemble (3,0) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost3_1_0 : Panel (3,1) 0 :=
  assemble (3,1) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost3_2_0 : Panel (3,2) 0 :=
  assemble (3,2) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem centered3 : ∀ j, Panel (3,j) 0 :=
  partitions 3 cost3_0_0 cost3_1_0 cost3_2_0

private theorem cost4_0_0 : Panel (4,0) 0 :=
  assemble (4,0) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost4_1_0 : Panel (4,1) 0 :=
  assemble (4,1) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost4_2_0 : Panel (4,2) 0 :=
  assemble (4,2) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem centered4 : ∀ j, Panel (4,j) 0 :=
  partitions 4 cost4_0_0 cost4_1_0 cost4_2_0

private theorem cost5_0_0 : Panel (5,0) 0 :=
  assemble (5,0) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost5_1_0 : Panel (5,1) 0 :=
  assemble (5,1) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost5_2_0 : Panel (5,2) 0 :=
  assemble (5,2) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem centered5 : ∀ j, Panel (5,j) 0 :=
  partitions 5 cost5_0_0 cost5_1_0 cost5_2_0

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
