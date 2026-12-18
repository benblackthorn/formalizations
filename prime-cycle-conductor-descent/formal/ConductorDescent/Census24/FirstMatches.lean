module

public import ConductorDescent.Census24.RootProposal
import ConductorDescent.Census24.Segments

/-!
# The first 31,806 addresses

The four checks cover the entire ordered sequence. Three seam
tests then recover the comparisons between sections.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

private theorem start :
    passes initialRule ((initialReport.1.drop 0).take 64) = true := by decide +kernel

private theorem second :
    passes initialRule ((initialReport.1.drop 64).take 64) = true := by decide +kernel

private theorem third :
    passes initialRule ((initialReport.1.drop 128).take 64) = true := by decide +kernel

private theorem last :
    passes initialRule (initialReport.1.drop 192) = true := by decide +kernel

theorem first_matches : Complete 3 initialMenu initialMenu initialReport.2 := by
  apply verified initialReport
  rw [audit, Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  have h₃ := passes_prefix third last (by decide +kernel)
  have h₂ := passes_prefix second h₃ (by decide +kernel)
  have h₁ := passes_prefix start h₂ (by decide +kernel)
  exact h₁

end ConductorDescent.Census24
