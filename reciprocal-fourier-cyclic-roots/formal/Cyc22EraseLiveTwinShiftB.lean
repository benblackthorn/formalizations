module

public import Cyc22EraseLiveTwinPanel

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators

private theorem cost0_1_0 : Panel (0,1) 0 :=
  assemble (0,1) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_1_1 : Panel (0,1) 1 :=
  assemble (0,1) 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_1_2 : Panel (0,1) 2 :=
  assemble (0,1) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_1_3 : Panel (0,1) 3 :=
  assemble (0,1) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_1_4 : Panel (0,1) 4 :=
  assemble (0,1) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_1_5 : Panel (0,1) 5 :=
  assemble (0,1) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_1_6 : Panel (0,1) 6 :=
  assemble (0,1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_1_7 : Panel (0,1) 7 :=
  assemble (0,1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_1_8 : Panel (0,1) 8 :=
  assemble (0,1) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_1_9 : Panel (0,1) 9 :=
  assemble (0,1) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_1_10 : Panel (0,1) 10 :=
  assemble (0,1) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shifted1 : ∀ c, Panel (0,1) c :=
  all_shifts (0,1) cost0_1_0 cost0_1_1 cost0_1_2 cost0_1_3 cost0_1_4 cost0_1_5
    cost0_1_6 cost0_1_7 cost0_1_8 cost0_1_9 cost0_1_10

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
