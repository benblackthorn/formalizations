module

import ConductorDescent.Applications.FourBatch1
import ConductorDescent.Applications.FourBatch2
import ConductorDescent.Applications.FourBatch3
public import ConductorDescent.Applications.FourBatch4

/-!
# The four windows cover the roster
-/

public section

namespace ConductorDescent.FourBlocks

open DigitCheck Triples

theorem locate {i : ℕ} (hi : i < rows) :
    ∃ a j, a + j = i ∧ j < span ∧ irregular a = 0 ∧ witnesses a = DigitCheck.mask span := by
  unfold rows at hi
  unfold span
  by_cases h₁ : i < 31980
  · exact ⟨0, i, by omega, h₁, range1⟩
  by_cases h₂ : i < 63960
  · exact ⟨31980, i - 31980, by omega, by omega, range2⟩
  by_cases h₃ : i < 95940
  · exact ⟨63960, i - 63960, by omega, by omega, range3⟩
  exact ⟨95940, i - 95940, by omega, by omega, range4⟩

end ConductorDescent.FourBlocks
