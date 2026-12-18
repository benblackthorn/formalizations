module

public import ConductorDescent.SmallNorm.NineFifteenthCodes
public import ConductorDescent.SmallNorm.CoordinateFrame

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

private def fiveSevenFrame : Frame 9 3 :=
  ⟨0, 1, ![4, 7, 8],
    ![0x0, 0x1000, 0x81, 0x1117, 0x1, 0x1010, 0x3136, 0x10, 0x100]⟩

private def fiveSevenWeights : Fin 9 → ℕ :=
  ![0,
    0,
    (0x8000000000000001000000000000800000000000000 +
     0x100000000000000000001000000100000008000000800 * 2 ^ 240),
    (0x1000000100000008000000800000000000000000008 +
     0x1000000000000800000000000000100 * 2 ^ 240),
    0,
    (0x100000008000000800000000000000000008000000000000001000000 +
     0x800000000000000100000000000000000001000 * 2 ^ 240),
    (0x200000008000002700000000000007000007000000100000002000000 +
     0x800000800000000000008100000700000001000001200 * 2 ^ 240),
    0,
    0]

private theorem fiveSeven_ready :
    fiveSevenFrame.Ready fifteen (Fifteenth.freeFive 7) fiveSevenWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem fiveSeven_colors :
    ∀ y, (∑ i, 16 ^ fiveSevenFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_three
  decide +kernel

private theorem fiveSeven_times : ∀ y, fiveSevenFrame.total y ≠ 511 := by
  apply tuple_three
  decide +kernel

theorem fiveSeven_excluded (sys : Equations fifteen (Fifteenth.freeFive 7) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.nine fiveSeven_ready sys fiveSeven_colors
  exact fiveSeven_times y total

private def fiveFourteenFrame : Frame 9 3 :=
  ⟨0, 4, ![5, 7, 8],
    ![0x0, 0x8271, 0x8451, 0x7281, 0x1000, 0x1, 0x1360, 0x10, 0x100]⟩

private def fiveFourteenWeights : Fin 9 → ℕ :=
  ![0,
    (0x600000005000004300000000000005000003000000200000006000000 +
     0x700000500000000000007400000500000002000004400 * 2 ^ 240),
    (0x400000001000000500000000000000000005000000400000004000000 +
     0x500000100000000000005800000000000004000008000 * 2 ^ 240),
    (0x600000005000005300000100000004000003800000200000006000008 +
     0x700000500000001000007400000400000002000004500 * 2 ^ 240),
    0,
    0,
    (0x700000004000004200000000000005000002000000200000007000000 +
     0x700000400000000000007500000500000002000005400 * 2 ^ 240),
    0,
    0]

private theorem fiveFourteen_ready :
    fiveFourteenFrame.Ready fifteen (Fifteenth.freeFive 14) fiveFourteenWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem fiveFourteen_colors :
    ∀ y, (∑ i, 16 ^ fiveFourteenFrame.colors y i) ≠ (819 : ℕ) := by
  apply tuple_three
  decide +kernel

/-- The six assignments of times surviving the linear conditions. -/
@[expose]
def times : Fin 6 → Fin 9 → ℕ :=
  ![![0, 8, 6, 3, 1, 2, 7, 5, 4],
    ![0, 3, 5, 8, 1, 2, 4, 6, 7],
    ![0, 6, 8, 7, 1, 5, 4, 2, 3],
    ![0, 8, 3, 2, 1, 5, 7, 4, 6],
    ![0, 2, 6, 4, 1, 8, 7, 3, 5],
    ![0, 6, 5, 3, 1, 8, 4, 7, 2]]

private theorem fiveFourteen_times :
    ∀ y, fiveFourteenFrame.total y = 511 → ∃ j, ∀ i, fiveFourteenFrame.times y i = times j i := by
  apply tuple_three
  decide +kernel

theorem fiveFourteen_limit (sys : Equations fifteen (Fifteenth.freeFive 14) t) :
    ∃ x, Numbered t 0 4 x ∧ ∃ j, ∀ i, (x i).val = times j i := by
  obtain ⟨x, num, y, eq, total⟩ := Frame.nine fiveFourteen_ready sys fiveFourteen_colors
  obtain ⟨j, hj⟩ := fiveFourteen_times y total
  exact ⟨x, num, j, fun i => (eq i).trans (hj i)⟩

end ConductorDescent.SmallNorm.Time.Nine
