module

public import ConductorDescent.Applications.MiddleFull
public import ConductorDescent.Applications.CoverCriterion
import ConductorDescent.Applications.MotionPermute

/-!
# The first possible common interval

In a minimum counterexample the two intervals have equal
span. At span three, both rows occupy all four levels
of their respective intervals.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open MiddleMasks

variable {K : Type*} [Field K] [CharP K 5] [IsAlgClosed K] {ω : K}
variable {U V : Heights} {a b : ℤ} {n : ℕ} {A B : CyclicTime 29 → ℂ}

theorem span_three (hn : n < 327) (h : MinimalMotion.Candidate n U V)
    (hf : Frame A B U V 5) (hu : Band U a 3) (hv : Band V b 3) :
    Occupied U a ∧ Occupied V b := by
  rcases h.full with h₁ | h₂
  · have he := occupied hu h₁
    exact ⟨he, fill (r := false) hn hu hv (hf.counts 0) h.first he⟩
  have he := occupied hv h₂
  exact ⟨fill (r := true) hn hv hu (hf.swap.counts 0) h.second he, he⟩

theorem failure_iff_middle (hω : IsPrimitiveRoot ω 29) :
    ¬StableFrom 2 ↔
      ∃ n < 327, ∃ U V, MinimalMotion.Candidate n U V ∧
        (levels U).card + (levels V).card ≤ 10 ∧
        (∃ a b w, 3 ≤ w ∧ w ≤ 24 ∧ Band U a w ∧ Band V b w ∧
          (∃ i, a < U i ∧ U i < a + w) ∧ (∃ i, b < V i ∧ V i < b + w) ∧
          Ends U V a b w ∧ Ends V U b a w ∧ Test ω U V a b w ∧
          (w = 3 → Occupied U a ∧ Occupied V b)) ∧
        ∃ A B, Frame A B U V 5 := by
  rw [failure_iff_ten hω]
  constructor
  · rintro ⟨n, hn, U, V, h, ht, ⟨a, b, w, hl, hh, hu, hv, hi, hj, hx, hy, he⟩, A, B, hf⟩
    refine ⟨n, hn, U, V, h, ht,
      ⟨a, b, w, hl, hh, hu, hv, hi, hj, hx, hy, he, ?_⟩, A, B, hf⟩
    rintro rfl
    exact span_three hn h hf hu hv
  rintro ⟨n, hn, U, V, h, ht, ⟨a, b, w, hl, hh, hu, hv, hi, hj, hx, hy, he, _⟩, hf⟩
  exact ⟨n, hn, U, V, h, ht, ⟨a, b, w, hl, hh, hu, hv, hi, hj, hx, hy, he⟩, hf⟩

end ConductorDescent.HeightFactors
