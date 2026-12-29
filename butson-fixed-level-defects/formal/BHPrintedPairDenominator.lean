module

public import BHPrintedPairStatements

import BHP12BlockSolution
import BHP12RatesSolution
import BHP12FamilyGauge
import BHPrintedPairSolution

public section

namespace BHPrintedPair.Transfer.Quintic
open Filter

private theorem order (r : ℕ) : Fintype.card (P12.Word r) = P12.N r := by
  change Fintype.card (Fin r → ZMod 5 × ZMod 5) = 25^r
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card]

private theorem loss (r : ℕ) :
    P12.R P12.J r ≤ (P12.markedDim Complex.ofRealHom P12.J r : ℝ) +
      2 * (P12.N r : ℝ) := by
  have le : P12.full Complex.ofRealHom P12.J r ≤
      P12.markedDim Complex.ofRealHom P12.J r + 2 * Fintype.card (P12.Word r) :=
    by
      obtain ⟨hf, ha⟩ := BHP12Block.distinguished_ranks Complex.ofRealHom
      have cut : BHP12Rates.fullRank Complex.ofRealHom r =
          (2 * Fintype.card (P12.Word r) - 1) +
            BHP12Rates.firstRank Complex.ofRealHom r := by
        rw [BHP12Rates.Solution.full_read Complex.ofRealHom,
          BHP12Rates.Solution.first_read Complex.ofRealHom]
        exact (Butson.DirectionLaw.Optimizer.Monomial.FamilyRates.same_gauge
          Butson.ShiftChart.BaseComparison.exceptional r (P12.zeroWord r)).1
      rw [hf, ha, cut, Nat.add_comm (BHP12Rates.firstRank Complex.ofRealHom r)]
      exact Nat.add_le_add (Nat.sub_le _ 1) (Nat.le_refl _)
  rw [order r] at le
  have h : (P12.full Complex.ofRealHom P12.J r : ℝ) ≤
      ((P12.markedDim Complex.ofRealHom P12.J r + 2 * P12.N r : ℕ) : ℝ) :=
    Nat.cast_le.mpr le
  rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
  exact h

/-- Prove positivity from the full rank, before using a ratio of marked ranks.
    The two strips cost at most 2N by rank-nullity. -/
theorem denominator :
    ∀ᶠ r in atTop, 0 < (P12.markedDim Complex.ofRealHom P12.J r : ℝ) := by
  obtain ⟨s, near⟩ := Metric.tendsto_atTop.mp P12.quintic_positive_share.1
    (1 / 20) (by norm_num)
  refine eventually_atTop.mpr ⟨max 2 s, ?_⟩
  intro r hr
  have two : 2 ≤ r := (le_max_left _ _).trans hr
  have large : 40 < (P12.N r : ℝ) := by
    have h : (40 : ℕ) < P12.N r :=
      lt_of_lt_of_le (by decide : 40 < 25^2) (Nat.pow_le_pow_right (by decide : 0 < 25) two)
    have c : ((40 : ℕ) : ℝ) < (P12.N r : ℝ) := Nat.cast_lt.mpr h
    rw [show ((40 : ℕ) : ℝ) = 40 by norm_num] at c
    exact c
  have pos : 0 < (P12.N r : ℝ) := lt_trans (by norm_num) large
  have close := near r ((le_max_right _ _).trans hr)
  rw [Real.dist_eq] at close
  have lower : 1 / 20 < P12.R P12.J r / (P12.N r : ℝ)^2 := by
    linarith [(abs_lt.mp close).1]
  have bigger := (lt_div_iff₀ (pow_pos pos 2)).mp lower
  have quad : 40 * (P12.N r : ℝ) < (P12.N r : ℝ)^2 := by
    rw [pow_two]
    exact mul_lt_mul_of_pos_right large pos
  linarith only [loss r, quad, bigger]

end BHPrintedPair.Transfer.Quintic
