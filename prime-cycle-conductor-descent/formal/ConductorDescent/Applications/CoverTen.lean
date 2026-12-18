module

public import ConductorDescent.Applications.CoverLevels

/-!
# At most ten occupied heights in a minimum frame

Of the twelve available pentagons, at least two are repeated
at the endpoints. If one row has no repetition at either end,
the other row must have one at each.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Finset

variable {U V : Heights} {a b : ℤ} {n w : ℕ} {A B : CyclicTime 29 → ℂ}

theorem endpoint_budget (h : Band U a w)
    (hf : Partition 6 (completedRow A) (completed U)) :
    (levels U).card + extra U a + extra U (a + w) ≤ 6 := by
  have hh : ({a, a + w} : Finset ℤ) ⊆ levels U :=
    insert_subset (member.mpr h.low) (singleton_subset_iff.mpr (member.mpr h.high))
  have he := sum_le_sum_of_subset (f := extra U) hh
  rw [sum_insert (by simp only [mem_singleton]; have := h.pos; omega), sum_singleton] at he
  have := available hf
  omega

theorem repeated (hu : Ends U V a b w) (hv : Ends V U b a w) :
    2 ≤ extra U a + extra U (a + w) + extra V b + extra V (b + w) := by
  unfold Ends at hu hv
  unfold extra
  split_ifs <;> omega

theorem ten (h : MinimalMotion.Candidate n U V) (hf : Frame A B U V 5) :
    (levels U).card + (levels V).card ≤ 10 := by
  obtain ⟨a, r, hu⟩ := exists_band h.split.1
  obtain ⟨b, s, hv⟩ := exists_band h.split.2
  obtain rfl := equal_spans hu hv (hf.counts 0)
  obtain ⟨_, _, h₁, h₂⟩ := candidate_ends h hf hu hv
  have := repeated h₁ h₂
  have := endpoint_budget hu hf.rows.1
  have := endpoint_budget hv hf.rows.2
  omega

end ConductorDescent.HeightFactors
