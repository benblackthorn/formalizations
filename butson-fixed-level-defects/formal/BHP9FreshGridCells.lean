module

public import BHP9FreshGridData

public section

/- One finite cell per kernel decision. No determinant computation in the kernel. -/
namespace BHP9.Fresh.Grid

/-- Entrywise reduction of the projected numerator at `√3 = 9` modulo thirteen. -/
@[expose] def cell (i j : N) : Prop :=
  ((num i j).re + (num i j).im * 9) % 13 = (reduced i j * den j) % 13

/-- Sum fifteen integral terms over the selected coordinates. -/
@[expose] def fold15 (f : N → ℤ) : ℤ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
    (f 10 + (f 11 + (f 12 + (f 13 + (f 14))))))))))))))

/-- Integer product entry of the reduced sample and its proposed right inverse. -/
@[expose] def dot (i j : N) : ℤ := fold15 fun k => reduced i k * inverse k j

/-- The product entry equals the corresponding identity entry modulo thirteen. -/
@[expose] def dual (i j : N) : Prop := dot i j % 13 = (if i = j then (1:ℤ) else 0) % 13

theorem den_ok (j : N) : 0 < den j ∧ den j % 13 ≠ 0 := by
  fin_cases j <;> decide +kernel

private theorem cell0 (j : N) : cell 0 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell1 (j : N) : cell 1 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell2 (j : N) : cell 2 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell3 (j : N) : cell 3 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell4 (j : N) : cell 4 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell5 (j : N) : cell 5 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell6 (j : N) : cell 6 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell7 (j : N) : cell 7 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell8 (j : N) : cell 8 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell9 (j : N) : cell 9 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell10 (j : N) : cell 10 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell11 (j : N) : cell 11 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell12 (j : N) : cell 12 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell13 (j : N) : cell 13 j := by
  unfold cell
  fin_cases j <;> decide +kernel

private theorem cell14 (j : N) : cell 14 j := by
  unfold cell
  fin_cases j <;> decide +kernel

theorem cell_ok (i j : N) : cell i j := by
  fin_cases i
  · exact cell0 j
  · exact cell1 j
  · exact cell2 j
  · exact cell3 j
  · exact cell4 j
  · exact cell5 j
  · exact cell6 j
  · exact cell7 j
  · exact cell8 j
  · exact cell9 j
  · exact cell10 j
  · exact cell11 j
  · exact cell12 j
  · exact cell13 j
  · exact cell14 j

private theorem dual0 (j : N) : dual 0 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual1 (j : N) : dual 1 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual2 (j : N) : dual 2 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual3 (j : N) : dual 3 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual4 (j : N) : dual 4 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual5 (j : N) : dual 5 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual6 (j : N) : dual 6 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual7 (j : N) : dual 7 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual8 (j : N) : dual 8 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual9 (j : N) : dual 9 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual10 (j : N) : dual 10 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual11 (j : N) : dual 11 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual12 (j : N) : dual 12 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual13 (j : N) : dual 13 j := by
  unfold dual
  fin_cases j <;> decide +kernel

private theorem dual14 (j : N) : dual 14 j := by
  unfold dual
  fin_cases j <;> decide +kernel

theorem dual_ok (i j : N) : dual i j := by
  fin_cases i
  · exact dual0 j
  · exact dual1 j
  · exact dual2 j
  · exact dual3 j
  · exact dual4 j
  · exact dual5 j
  · exact dual6 j
  · exact dual7 j
  · exact dual8 j
  · exact dual9 j
  · exact dual10 j
  · exact dual11 j
  · exact dual12 j
  · exact dual13 j
  · exact dual14 j

end BHP9.Fresh.Grid
