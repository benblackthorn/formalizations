module

public import ConductorDescent.Statements.FirstExamples
import ConductorDescent.Interval.EightExamples
import ConductorDescent.Interval.FifteenExhaustion
import ConductorDescent.Interval.Small.Eight.Conclusion
import ConductorDescent.Interval.AssemblyCounts
import ConductorDescent.Interval.CountPairs
import ConductorDescent.Interval.Counting

/-!
# Four counts at length eight

Count the normalized pairs in both alphabets. The larger alphabet has
225 choices of phases over each pair, even if we restrict to the
normalized ternary subset.
-/

public section

namespace ConductorDescent

open ConductorDescent.Interval

/-- A separate count of the part whose normalization uses only third roots. -/
theorem ordered_at_eight :
    let T := normalizedPairs 3 (CyclicTime 8)
    let N := normalizedPairs 15 (CyclicTime 8)
    T.encard = 384 ∧ N.encard = 2432 ∧
      (legendrePairs 15 (CyclicTime 8)).encard = 547200 ∧
      (⋃ P ∈ T, normalizationFibre 15 P).encard = 86400 := by
  intro T N
  have n : Fintype.card (CyclicTime 8) = 8 := by simp [CyclicTime]
  have size : 1 < Fintype.card (CyclicTime 8) := by omega
  have sm : T.encard = 384 := Examples.pairs_at_eight.2
  have lg : N.encard = 2432 := (Eight.normalized_fifteen (Boundary.root_primitive 15
    (by decide))).2
  have sub : T ⊆ N := normalized_mono (by decide : 3 ∣ 15)
  have result := Small.EightSites.at_eight (k := 15) (by decide) (by decide +kernel) n
  have count := (Assembly.counts (k := 15) (r := 3) (by decide) size Nat.prime_three
    (by decide) (by rw [n]; decide) result).2.2.1
  change _ = _ * N.encard at count
  refine ⟨sm, lg, ?_, ?_⟩
  · rw [count, lg]
    norm_num
  · rw [count_selected (by decide : 0 < 15) size sub, sm]
    norm_num

theorem ordered_at_eight_statement : OrderedAtEight := ordered_at_eight

end ConductorDescent
