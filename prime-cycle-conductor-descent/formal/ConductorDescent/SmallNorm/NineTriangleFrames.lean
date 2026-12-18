module

public import ConductorDescent.SmallNorm.NineFifteenthCodes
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

private def threeZeroFrame : Frame 9 3 :=
  ⟨0, 1, ![6, 7, 8],
    ![0x0, 0x1000, 0x2171, 0x1180, 0x180, 0x8171, 0x1, 0x10, 0x100]⟩

private def triangleWeights : Fin 9 → ℕ :=
  ![0,
    0,
    (0x1000000800000008000000100000200000000000001 +
     0x700000000000008000007000000800000002000000100 * 2 ^ 240),
    (0x1000000000000008000000000000100000000000000 +
     0x800000000000000000008000000800000001000000100 * 2 ^ 240),
    (0x100000008000000800000000000000000008000000000000001000000 +
     0x800000000000000100000000000000000001000 * 2 ^ 240),
    (0x200000008000000700000800000000000007100000000000002000001 +
     0x800000008000000100000000000000000001000 * 2 ^ 240),
    0,
    0,
    0]

private theorem threeZero_ready :
    threeZeroFrame.Ready fifteen (Fifteenth.freeThree 0) triangleWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem threeZero_colors :
    ∀ y, (∑ i, 16 ^ threeZeroFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_three
  decide +kernel

private theorem threeZero_times : ∀ y, threeZeroFrame.total y ≠ 511 := by
  apply tuple_three
  decide +kernel

theorem threeZero_excluded (sys : Equations fifteen (Fifteenth.freeThree 0) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine threeZero_ready sys threeZero_colors
  exact threeZero_times y total

private def threeSevenFrame : Frame 9 3 :=
  ⟨1, 2, ![6, 7, 8],
    ![0x8180, 0x0, 0x1000, 0x108, 0x8000, 0x7000, 0x1, 0x10, 0x100]⟩

private def threeSevenWeights : Fin 9 → ℕ :=
  ![(0x1000000800000008000000100000200000000000001 +
     0x700000000000008000007000000800000002000000100 * 2 ^ 240),
    0,
    0,
    (0x1000000000000008000000000000100000000000000 +
     0x800000000000000000008000000800000001000000100 * 2 ^ 240),
    (0x100000008000001800000800000008000008100000200000001000001 +
     0x700000800000008000007100000800000002000001100 * 2 ^ 240),
    (0x200000008000002700000600000007000007300000400000002000003 +
     0x500000800000006000005100000700000004000001200 * 2 ^ 240),
    0,
    0,
    0]

private theorem threeSeven_ready :
    threeSevenFrame.Ready fifteen (Fifteenth.freeThree 7) threeSevenWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem threeSeven_colors :
    ∀ y, (∑ i, 16 ^ threeSevenFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_three
  decide +kernel

private theorem threeSeven_times : ∀ y, threeSevenFrame.total y ≠ 511 := by
  apply tuple_three
  decide +kernel

theorem threeSeven_excluded (sys : Equations fifteen (Fifteenth.freeThree 7) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine threeSeven_ready sys threeSeven_colors
  exact threeSeven_times y total

private def threeFourteenFrame : Frame 9 3 :=
  ⟨0, 1, ![6, 7, 8],
    ![0x0, 0x1000, 0x2108, 0x1108, 0x702, 0x8684, 0x1, 0x10, 0x100]⟩

private theorem threeFourteen_ready :
    threeFourteenFrame.Ready fifteen (Fifteenth.freeThree 14) triangleWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem threeFourteen_colors :
    ∀ y, (∑ i, 16 ^ threeFourteenFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_three
  decide +kernel

private theorem threeFourteen_times : ∀ y, threeFourteenFrame.total y ≠ 511 := by
  apply tuple_three
  decide +kernel

theorem threeFourteen_excluded (sys : Equations fifteen (Fifteenth.freeThree 14) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine threeFourteen_ready sys threeFourteen_colors
  exact threeFourteen_times y total

private def threeTwentyOneFrame : Frame 9 3 :=
  ⟨0, 1, ![6, 7, 8],
    ![0x0, 0x1000, 0x2846, 0x1027, 0x81, 0x8081, 0x1, 0x10, 0x100]⟩

private theorem threeTwentyOne_ready :
    threeTwentyOneFrame.Ready fifteen (Fifteenth.freeThree 21) triangleWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem threeTwentyOne_colors :
    ∀ y, (∑ i, 16 ^ threeTwentyOneFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_three
  decide +kernel

private theorem threeTwentyOne_times : ∀ y, threeTwentyOneFrame.total y ≠ 511 := by
  apply tuple_three
  decide +kernel

theorem threeTwentyOne_excluded (sys : Equations fifteen (Fifteenth.freeThree 21) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine threeTwentyOne_ready sys threeTwentyOne_colors
  exact threeTwentyOne_times y total

private def threeTwentyEightFrame : Frame 9 3 :=
  ⟨0, 2, ![6, 7, 8],
    ![0x0, 0x5180, 0x1000, 0x5000, 0x108, 0x4000, 0x1, 0x10, 0x100]⟩

private def threeTwentyEightWeights : Fin 9 → ℕ :=
  ![0,
    (0x4000000500000005000000400000800000000000004 +
     0x100000000000005000001000000500000008000000400 * 2 ^ 240),
    0,
    (0x5000000500000004000000400000000000000000004 +
     0x5000000000000400000000000000500 * 2 ^ 240),
    (0x100000008000000800000000000000000008000000000000001000000 +
     0x800000000000000100000000000000000001000 * 2 ^ 240),
    (0x200000008000005700000300000004000007600000100000002000006 +
     0x800000800000003000008100000400000001000001500 * 2 ^ 240),
    0,
    0,
    0]

private theorem threeTwentyEight_ready :
    threeTwentyEightFrame.Ready fifteen (Fifteenth.freeThree 28) threeTwentyEightWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem threeTwentyEight_colors :
    ∀ y, (∑ i, 16 ^ threeTwentyEightFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_three
  decide +kernel

private theorem threeTwentyEight_times : ∀ y, threeTwentyEightFrame.total y ≠ 511 := by
  apply tuple_three
  decide +kernel

theorem threeTwentyEight_excluded (sys : Equations fifteen (Fifteenth.freeThree 28) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine threeTwentyEight_ready sys threeTwentyEight_colors
  exact threeTwentyEight_times y total

end ConductorDescent.SmallNorm.Time.Nine
