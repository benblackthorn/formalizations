module

public import ConductorDescent.Applications.LeastCandidate
public import ConductorDescent.Applications.CoverExtreme

/-!
# Endpoint restrictions in a minimum counterexample

Both parity splits persist in the two occupied height intervals.
Each interval has an interior site, so the size comparison
applies in both orders on the same primitive frame.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Refinement

variable {U V : Heights} {a b : ℤ} {n w : ℕ} {A B : CyclicTime 29 → ℂ}

private theorem odd_full (h : Full U) : ∃ i, Odd (U i) := by
  obtain ⟨i, hi⟩ := h 1
  change U i % 4 = 1 at hi
  exact ⟨i, Int.odd_iff.mpr (by omega)⟩

theorem candidate_ends (h : MinimalMotion.Candidate n U V) (hf : Frame A B U V 5)
    (hu : Band U a w) (hv : Band V b w) :
    (∃ i, a < U i ∧ U i < a + w) ∧ (∃ i, b < V i ∧ V i < b + w) ∧
    Ends U V a b w ∧ Ends V U b a w := by
  have ho : ∃ i, Odd (U i) ∨ Odd (V i) := by
    rcases h.full with h₁ | h₂
    · obtain ⟨i, hi⟩ := odd_full h₁
      exact ⟨i, Or.inl hi⟩
    obtain ⟨i, hi⟩ := odd_full h₂
    exact ⟨i, Or.inr hi⟩
  have ha := (hf.counts 4).odd_pair ho
  have hc := hf.counts 0
  have h₁ := hu.three hc.marks.1 ha.first.1 h.split.1
  have h₂ := hv.three hc.marks.2 ha.second.1 h.split.2
  exact ⟨h₁, h₂, endpoints hu hv hc h₁ h₂⟩

end ConductorDescent.HeightFactors
