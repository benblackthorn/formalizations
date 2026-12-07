/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.BinomialFromMeasure
public import HadamardCount.LatticePoints.Density.MaximizerDensity
import HadamardCount.LatticePoints.LogConcaveSubgaussian
import HadamardCount.LatticePoints.BinomialRate
import HadamardCount.LatticePoints.Gaussian.GramCovolume
import HadamardCount.LatticePoints.Density.Existence

/-!
# Proposition 2.3 and Corollary 2.4

The existence direction of Theorem 1.1 of Letwin, Reis and Rothvoss
(`Density.logConcaveDensity_of_dualWeaklyStable`) and the subgaussian bound for even
strongly log-concave densities give, for the dual of a weakly stable lattice, the measure
that `BinomialFromMeasure` needs. This proves Proposition 2.3 (`card_ball_le_binomial`,
`log_card_ball_le`) and Corollary 2.4 (`log_card_ball_le_rate`) for a lattice of rank `k`
in a subspace `V`, with the translate and the centre anywhere in `E`. Weak stability
enters in its covolume form `CovolumeLowerBound`.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal InnerProductSpace

namespace HadamardCount.LatticePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section LogConcave

variable [MeasurableSpace E] [BorelSpace E]

/-- If the dual of the lattice spanned by `b` is weakly stable, the density of
Theorem 1.1 of Letwin, Reis and Rothvoss gives a probability measure whose image modulo
the lattice is invariant under translation and which is subgaussian with proxy
`e/(2π)`. -/
theorem hasUniformSubgaussianMeasure_of_dualWeaklyStable {n : ℕ} (b : Basis (Fin n) ℝ E)
    (h : DualWeaklyStable (Submodule.span ℤ (Set.range b))) :
    HasUniformSubgaussianMeasure (basisLattice b) := by
  obtain ⟨P⟩ := Density.logConcaveDensity_of_dualWeaklyStable b h
  let f := P.density
  let μ := Density.densityMeasure f
  have hμ : IsProbabilityMeasure μ := P.probability
  have H := evenStrongLogConcave_mgf f P.smooth.continuous.measurable
    P.positive P.even P.integral_one Density.densityCurvature
    Density.densityCurvature_pos P.curvature
  refine ⟨μ,hμ,P.uniform,?_⟩
  simpa only [SubgaussianMeasure,Density.densityMeasure,μ,Density.densityCurvature,inv_div] using H

end LogConcave

/-- Proposition 2.3, first assertion. Let `L` be a weakly stable lattice of rank `k`
spanning the subspace `V`. Every closed ball of radius `r` contains at most
`2 binom(k + d, d)` points of the translate `x + L`, where `d = ⌈4πe r²⌉`. -/
theorem card_ball_le_binomial : CardBallLeBinomial := by
  intro E _ _ _ k V b H x c r
  let : MeasurableSpace V := borel _
  have : BorelSpace V := ⟨rfl⟩
  have Hw := (weaklyStableGram_iff_covolumeLowerBound _ _).mpr ⟨one_pos, H⟩
  have HD := (dualWeaklyStable_reciprocal_iff b).mpr Hw
  exact ambientTranslateBall_card_le_binomial_of_measure V b Hw
    (hasUniformSubgaussianMeasure_of_dualWeaklyStable (reciprocalBasis b) HD) x c r

/-- Proposition 2.3, second assertion. Let `h ≥ 1`, `D ≥ 1` and `N ≥ 0`, and let `L` be
a `D`-weakly stable lattice of rank `k ≤ hN` spanning the subspace `V`. A closed ball of
radius `r ≤ A√N` contains `M` points of `x + L`, where
`log max(1, M) ≤ (1 + (8πe + 12)A²)(N/D²) log(3hD²)`, the bound (2.1). -/
theorem log_card_ball_le : LogCardBallLe := by
  intro E _ _ _ k V b x c A N D h r hN hD hh H hn hr
  let : MeasurableSpace V := borel _
  have : BorelSpace V := ⟨rfl⟩
  let hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let B := b.map (inverseDilate hD0)
  have Hw := inverseDilate_weaklyStable b hD0
    ((weaklyStableGram_iff_covolumeLowerBound _ _).mpr ⟨hD0, H⟩)
  have HD := (dualWeaklyStable_reciprocal_iff B).mpr Hw
  exact ambientTranslateBall_log_le_of_measure V b x c A N D h r hN hD hh H hn hr
    (hasUniformSubgaussianMeasure_of_dualWeaklyStable (reciprocalBasis B) HD)

/-- Corollary 2.4: under the hypotheses of `log_card_ball_le`,
`log max(1, M) ≤ (1 + (8πe + 12)A²)(N/D) log(3hD²)`. -/
theorem log_card_ball_le_rate : LogCardBallLeRate := by
  intro E _ _ _ k V b x c A N D h r hN hD hh H hn hr
  exact log_card_ball_le_rate_of_log_card_ball_le _ A N D h hN hD hh
    (log_card_ball_le V b x c A N D h r hN hD hh H hn hr)

end HadamardCount.LatticePoints
