module

public import BHC5DisplayStatement
import BHC5DisplaySolution

noncomputable section

namespace BHC5Printed.Witness
open Butson.SheetMeasure

public theorem first_clock :
    ∃ b : ℝ, 0 < b ∧
      share (ι := BHT4Printed.Word) BHT4Printed.power BHT4Printed.first b ∧
      ∃ m : ℕ, 0 < m ∧ m ∣ 5 ∧
        IsLeast (levels (ordinary 5 1)) 5 ∧
        share (ι := Word 5) (ordinary 5) (first 5) (b / (m : ℝ)) := by
  have divisible : 5 ∣ (5 : ℕ) := dvd_refl _
  have height : 0 < (1 : ℕ) := by decide
  obtain ⟨_, _, _, clocks⟩ := BHC5Printed.all_marks
  obtain ⟨_, _, _, levels5, _⟩ := clocks 5 divisible
  obtain ⟨b, hb, bare, read⟩ := BHC5Printed.answer
  obtain ⟨m, hm, divides, level, limit⟩ := read 5 divisible
  exact ⟨b, hb, bare, m, hm, divides, ⟨(levels5 1 height).1, (level 1 height).2⟩, limit⟩

end BHC5Printed.Witness
