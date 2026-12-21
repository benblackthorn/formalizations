module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADRate
public import ADIndep
public import ADRelative
public import ADSpectrum
public import ADDeficit
public import ADTensor

/-! The repeated-list estimate from Approximate Duality. -/

public section
noncomputable section

namespace ApproximateDuality

/-- The full uniform statement of Lemma 4.1. -/
theorem nine_holds : ∃ C : ℝ, 1 ≤ C ∧ nineAt C := by
  obtain ⟨A,hA,h⟩ := list_scale_holds
  exact ⟨A + 8001, by linarith, nine_of_listScale hA h⟩

/-- The weighted spectral count of Lemma 8.2. -/
theorem spectrum_holds : ∃ C : ℝ, 1 ≤ C ∧ spectrumAt C := by
  obtain ⟨A,hA,h9⟩ := nine_holds
  obtain ⟨B,hB,hrel⟩ := relative_of_deficit hA h9 (deficit_after_spread h9)
  exact ⟨A+B+12, by linarith, spectrum_of_relative hA hB h9 hrel⟩

/-- The repeated-list min-entropy bound and both upper comparisons. -/
theorem repetition_holds : repetition := repetition_of_spectrum spectrum_holds

end ApproximateDuality
