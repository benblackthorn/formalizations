module

public import Cyc22EraseLiveTwinPanel

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators

private theorem cost0_2_0 : Panel (0,2) 0 :=
  assemble (0,2) 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_2_1 : Panel (0,2) 1 :=
  assemble (0,2) 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_2_2 : Panel (0,2) 2 :=
  assemble (0,2) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_2_3 : Panel (0,2) 3 :=
  assemble (0,2) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_2_4 : Panel (0,2) 4 :=
  assemble (0,2) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_2_5 : Panel (0,2) 5 :=
  assemble (0,2) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_2_6 : Panel (0,2) 6 :=
  assemble (0,2) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_2_7 : Panel (0,2) 7 :=
  assemble (0,2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_2_8 : Panel (0,2) 8 :=
  assemble (0,2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_2_9 : Panel (0,2) 9 :=
  assemble (0,2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cost0_2_10 : Panel (0,2) 10 :=
  assemble (0,2) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shifted2 : ∀ c, Panel (0,2) c :=
  all_shifts (0,2) cost0_2_0 cost0_2_1 cost0_2_2 cost0_2_3 cost0_2_4 cost0_2_5
    cost0_2_6 cost0_2_7 cost0_2_8 cost0_2_9 cost0_2_10

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
