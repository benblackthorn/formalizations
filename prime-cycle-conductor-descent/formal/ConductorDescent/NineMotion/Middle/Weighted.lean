module

public import ConductorDescent.NineMotion.Middle.Entries
public import ConductorDescent.NineMotion.Middle.Combined

/-!
# An eighteen-bit field for each weighted sum

The formula uses signed intermediate values. Positivity
ensures nonnegative results and the row mass bounds these
results by 153600.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

open Pairs Lanes Triples Finset

/-- Pack the weighted sums in direction k for all partners of seed i. -/
@[expose] def weighted (i k : ℕ) : ℕ := OddCatalog.small (fun j =>
  (addUp (fun t => kernel (frequency j * t) * entries i t) 29).toNat) k

/-- The same directional energy evaluated on partner a alone. -/
@[expose] def sample (i k a : ℕ) : ℤ :=
  energy (score (seed i) (pick i a)) (frequency k)

variable {i k a : ℕ}

theorem weighted_word (i k : ℕ) :
    weighted i k = (word (length i) 18 (sample i k)).toNat := by
  rw [weighted,OddCatalog.small_eq,addUp_sum]
  simp only [entries_word,times,total]
  refine congrArg Int.toNat (word_congr ?_)
  intro b _
  rw [sample,energy,← addUp_sites,addUp_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sorted.range (h : sorted i) (hi : i < 183) (hk : k < 28) (ha : a < length i) :
    0 ≤ sample i k a ∧ sample i k a ≤ 153600 := by
  refine ⟨row_test (frequency_ne hk) _ _,?_⟩
  unfold sample
  apply le_trans (energy_bound (fun t => (score_range _ _ t).1) _)
  exact mul_le_mul_of_nonneg_left (row_total hi (h.size ha)) (by decide)

theorem sorted.occupies (h : sorted i) (hi : i < 183) (hk : k < 28) :
    fits (length i) 18 (sample i k) := by
  intro b hb
  have := h.range hi hk hb
  omega

end ConductorDescent.NineMotion.Middle.Rows
