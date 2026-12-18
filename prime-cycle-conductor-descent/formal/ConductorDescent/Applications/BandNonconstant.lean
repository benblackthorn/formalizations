module

public import ConductorDescent.Applications.BandCounts
public import ConductorDescent.Applications.BandNarrow
import ConductorDescent.Applications.RefinementSparse

/-!
# The pooled endpoint correlation is nonconstant

A constant correlation would leave one split parity class
without a full word in the recoded alphabet. This contradicts
the signed-mask calculation on the odd sites.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

variable {U V : Heights} {a b : ℤ} {w : ℕ}

theorem nonconstant (h : Band U a w) (g : Band V b w) (hc : Counts 0 U V)
    (hi : (∃ i, a < U i ∧ U i < a + w) ∨ (∃ i, b < V i ∧ V i < b + w)) :
    ¬∀ t, sameEnd U a w t + sameEnd V b w t =
      sameEnd U a w 1 + sameEnd V b w 1 := by
  intro he
  have ht := recoded h g hc he
  have hb : Counts 4 (ends U a w) (ends V b w) := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      simpa only [Int.emod_zero] using ht.first (fun x => f (x % 4))
        (by rwa [Int.zero_emod])
    · intro f hf
      simpa only [Int.emod_zero] using ht.second (fun x => f (x % 4))
        (by rwa [Int.zero_emod])
    intro f hf t
    simpa only [Int.emod_zero] using ht.lags (fun x => f (x % 4))
      (by rwa [Int.zero_emod]) t
  have ho : ∃ i, Odd (ends U a w i) ∨ Odd (ends V b w i) := by
    rcases hi with hu | hv
    · obtain ⟨i, hi⟩ := h.odd hu
      exact ⟨i, Or.inl hi⟩
    obtain ⟨i, hi⟩ := g.odd hv
    exact ⟨i, Or.inr hi⟩
  exact h.split (Refinement.sparse_codes (hb.odd_pair ho) ht
    (missing _ _ _) (missing _ _ _)).1

end ConductorDescent.HeightFactors
