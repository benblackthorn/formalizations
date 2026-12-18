module

public import ConductorDescent.SmallNorm.NineSeventhCodes
import ConductorDescent.SmallNorm.CoordinateFrame

/-!
# Time equations for the remaining words at order nine

A frame gives one linear substitution for each position.
The three-color test certifies that its unit is a generator.
The second test uses all nine positions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Nine

universe u

variable {G : Type u} [CommGroup G] {t : Fin 9 ≃ G}

private def doubleTwentyFrame : Frame 9 4 :=
  ⟨0, 3, ![5, 6, 7, 8],
    ![0x0, 0x27027, 0x18018, 0x10000, 0x10810, 0x1, 0x10, 0x100, 0x1000]⟩

private def doubleTwentyWeights : Fin 9 → ℕ :=
  ![0,
    (0x700000000200007200000000200002700002000500007700007000000007 +
     0x400002000000004000002000200000000005000700000 * 2 ^ 240),
    (0x700000000300007300000000100003600002000600006800006000000008 +
     0x300003000000003000001000200000000006000600000 * 2 ^ 240),
    0,
    (0x800000000000000200000100000000800001700000000000007 +
     0x100008000000001000002000000000000008000000000 * 2 ^ 240),
    0,
    0,
    0,
    0]

private theorem doubleTwenty_ready :
    doubleTwentyFrame.Ready heptad (Seventh.threeSix 20 20) doubleTwentyWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem doubleTwenty_colors :
    ∀ y, (∑ i, 16 ^ doubleTwentyFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_four
  decide +kernel

private theorem doubleTwenty_times : ∀ y, doubleTwentyFrame.total y ≠ 511 := by
  apply tuple_four
  intro x
  fin_cases x <;> decide +kernel

theorem doubleTwenty_excluded (sys : Equations heptad (Seventh.threeSix 20 20) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine doubleTwenty_ready sys doubleTwenty_colors
  exact doubleTwenty_times y total

private def pairsFiveFrame : Frame 9 1 :=
  ⟨0, 1, ![8],
    ![0x0, 0x10, 0x40, 0x60, 0x80, 0x20, 0x51, 0x41, 0x1]⟩

private def pairsFiveWeights : Fin 9 → ℕ :=
  ![0,
    0,
    (0x400002000600004700005000200007300005000500003700002000200007 +
     0x400006000500004700002000500007400005000200004 * 2 ^ 240),
    (0x500007000400005200004000700002500004000300005200007000700002 +
     0x600004000400006200007000400002500003000700005 * 2 ^ 240),
    (0x700003000200007500002000400005700002000100007500004000300005 +
     0x800002000200008600004000200006700001000400007 * 2 ^ 240),
    (0x200005000800002300007000500003100007000700001400006000500004 +
     0x200008000700002400005000700004200007000600002 * 2 ^ 240),
    (0x600007000400006100004000700001500003000300005200008000700002 +
     0x600004000400006200007000300002500003000800005 * 2 ^ 240),
    (0x400001000600004700006000200007300005000500003700002000100007 +
     0x400006000600004800002000500008300005000200003 * 2 ^ 240),
    0]

private theorem pairsFive_ready :
    pairsFiveFrame.Ready heptad (Seventh.pairsThree 5) pairsFiveWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem pairsFive_colors :
    ∀ y, (∑ i, 16 ^ pairsFiveFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_one
  decide +kernel

private theorem pairsFive_times : ∀ y, pairsFiveFrame.total y ≠ 511 := by
  apply tuple_one
  decide +kernel

theorem pairsFive_excluded (sys : Equations heptad (Seventh.pairsThree 5) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine pairsFive_ready sys pairsFive_colors
  exact pairsFive_times y total

private def pairsTwentyFrame : Frame 9 2 :=
  ⟨0, 1, ![7, 8],
    ![0x0, 0x100, 0x427, 0x527, 0x218, 0x318, 0x237, 0x1, 0x10]⟩

private def pairsTwentyWeights : Fin 9 → ℕ :=
  ![0,
    0,
    (0x500001000700005600006000200006200004000400002700003000100007 +
     0x500007000600005800002000400008300004000300003 * 2 ^ 240),
    (0x400000000700004700007000200007200005000400002700002000000007 +
     0x500007000700005000002000500000200004000200002 * 2 ^ 240),
    (0x500002000600005400006000100004300004000300003800005000200008 +
     0x600006000600006700001000400007300003000500003 * 2 ^ 240),
    (0x500001000700005500006000100005200004000400002800004000100008 +
     0x500007000600005800001000400008300004000400003 * 2 ^ 240),
    (0x500002000600005500006000100005300004000400003800004000200008 +
     0x500006000600005700001000400007300004000400003 * 2 ^ 240),
    0,
    0]

private theorem pairsTwenty_ready :
    pairsTwentyFrame.Ready heptad (Seventh.pairsThree 20) pairsTwentyWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem pairsTwenty_colors :
    ∀ y, (∑ i, 16 ^ pairsTwentyFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_two
  decide +kernel

private theorem pairsTwenty_times : ∀ y, pairsTwentyFrame.total y ≠ 511 := by
  apply tuple_two
  decide +kernel

theorem pairsTwenty_excluded (sys : Equations heptad (Seventh.pairsThree 20) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine pairsTwenty_ready sys pairsTwenty_colors
  exact pairsTwenty_times y total

private def pairsTwentyFiveFrame : Frame 9 1 :=
  ⟨0, 2, ![8],
    ![0x0, 0x30, 0x10, 0x20, 0x50, 0x70, 0x81, 0x41, 0x1]⟩

private def pairsTwentyFiveWeights : Fin 9 → ℕ :=
  ![0,
    (0x700000000200007600005000400006700002000200007500003000000005 +
     0x700002000500007000004000200000400002000300004 * 2 ^ 240),
    0,
    (0x600001000200006700004000400007700003000200007500002000100005 +
     0x700002000400007800004000300008500002000200005 * 2 ^ 240),
    (0x400000000400004400000000000004500005000400005000005000000000 +
     0x500004000000005000000000500000000004000500000 * 2 ^ 240),
    (0x200000000700002200004000400002200007000700002500007000000005 +
     0x200007000400002000004000700000500007000700005 * 2 ^ 240),
    (0x1000000000000008000000000000000000000000000000000100000 +
     0x800000800000000000008100000000000001 * 2 ^ 240),
    (0x400001000400004500008000000005500005000500005000004000100000 +
     0x400004000800004800000000500008100005000400001 * 2 ^ 240),
    0]

private theorem pairsTwentyFive_ready :
    pairsTwentyFiveFrame.Ready heptad (Seventh.pairsThree 25) pairsTwentyFiveWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem pairsTwentyFive_colors :
    ∀ y, (∑ i, 16 ^ pairsTwentyFiveFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_one
  decide +kernel

private theorem pairsTwentyFive_times : ∀ y, pairsTwentyFiveFrame.total y ≠ 511 := by
  apply tuple_one
  decide +kernel

theorem pairsTwentyFive_excluded (sys : Equations heptad (Seventh.pairsThree 25) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine pairsTwentyFive_ready sys pairsTwentyFive_colors
  exact pairsTwentyFive_times y total

private def pairsThirtyFrame : Frame 9 1 :=
  ⟨0, 1, ![8],
    ![0x0, 0x10, 0x20, 0x80, 0x70, 0x30, 0x71, 0x51, 0x1]⟩

private def pairsThirtyWeights : Fin 9 → ℕ :=
  ![0,
    0,
    (0x8000100000100000000100001800000000000008800008000800008 +
     0x1000000000100001000000001000000000800000 * 2 ^ 240),
    (0x1000000000800000000800008000000000800000100001000100001 +
     0x100000000000001800008000000008000008000100000 * 2 ^ 240),
    (0x2000800000700008000800007100000000800001100002000200001 +
     0x100008000800001700008000000007100008000200001 * 2 ^ 240),
    (0x800007000100008200000000100002800001000100008800007000700008 +
     0x800001000000008200001000100002000001000700000 * 2 ^ 240),
    (0x2000800000800008000800008100000000000001100001000200001 +
     0x8000800000700008000000007100000000100001 * 2 ^ 240),
    (0x100003000800001600008000700006100008000800001200003000300002 +
     0x100008000800001600007000800006100008000300001 * 2 ^ 240),
    0]

private theorem pairsThirty_ready :
    pairsThirtyFrame.Ready heptad (Seventh.pairsThree 30) pairsThirtyWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem pairsThirty_colors :
    ∀ y, (∑ i, 16 ^ pairsThirtyFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_one
  decide +kernel

private theorem pairsThirty_times : ∀ y, pairsThirtyFrame.total y ≠ 511 := by
  apply tuple_one
  decide +kernel

theorem pairsThirty_excluded (sys : Equations heptad (Seventh.pairsThree 30) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine pairsThirty_ready sys pairsThirty_colors
  exact pairsThirty_times y total

end ConductorDescent.SmallNorm.Time.Nine
