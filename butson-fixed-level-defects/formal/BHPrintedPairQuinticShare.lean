module

public import ButsonQuinticPrinted

import BHPrintedPairStatements
import BHPrintedPairProfiles
import BHPrintedPairSolution
import BHPrintedPairDenominator

public section

namespace BHPrintedPair.Transfer.Quintic

open Butson.Quintic
open Filter
open scoped Topology

private theorem size (r : ℕ) : wordSize r = (P12.N r : ℝ) := by
  norm_num [wordSize, P12.N, Nat.cast_pow]

theorem moving (o : ∀ r : ℕ, Fin r → Index) :
    (∀ᶠ r in atTop, 0 < R' J r (o r)) ∧
    Tendsto (fun r => S' J r (o r) / R' J r (o r)) atTop (𝓝 (1 / 663552)) := by
  simp only [real_mark, rational_mark, distinguished]
  exact ⟨denominator, P12.quintic_positive_share.2.2.2.1⟩

theorem quintic_positive_share :
    quinticProposition ∧ Tendsto (printedGap J) atTop (𝓝 (663551 / 6635520)) := by
  have hc : quinticProposition := by
    obtain ⟨e, j, ratio, _, top⟩ := P12.quintic_positive_share
    refine ⟨?_, ?_, ?_, moving, ?_⟩
    · simpa only [real, distinguished, size] using e
    · simpa only [rational, distinguished, size] using j
    · simpa only [real, rational, distinguished] using ratio
    · obtain ⟨b, winner, bounds⟩ := top
      intro P
      obtain ⟨a, here, le⟩ := bounds P
      refine ⟨a, b, ?_, ?_, le⟩
      · rw [every_gap]
        exact here
      · rw [every_gap, distinguished]
        exact winner
  refine ⟨hc, ?_⟩
  have h :
      printedGap J = fun r => |R J r / (wordSize r)^2 - S J r / (wordSize r)^2| := by
    funext r
    rw [printedGap, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (wordSize r))]
  rw [h, show (663551 / 6635520 : ℝ) = |1 / 10 - 1 / 6635520| by norm_num]
  exact (hc.1.sub hc.2.1).abs

end BHPrintedPair.Transfer.Quintic
