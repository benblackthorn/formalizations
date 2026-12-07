/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.LatticePoints
import HadamardCount.LatticePoints.CharacterApproximation

/-!
# Lemma 2.2: polynomial approximation of e^{iX} for subgaussian X

`exists_polynomial_approximation` proves `ExistsPolynomialApproximation` (Lemma 2.2).
For `v > 0` and an integer `ℓ ≥ 1`, the theorem gives a complex polynomial `P` of degree
at most `ℓ - 1`. The same polynomial works for every real random variable `X` with
integrable `e^{tX}` and `E[e^{tX}] ≤ e^{vt²/2}` for every real `t`. The squared error
`|e^{iX} - P(X)|²` is integrable. For every `ρ > 1`, its mean is at most
`e^{v(ρ-1)} ρ^{-ℓ} / (1 - ρ^{-1})`.
-/

public section

noncomputable section
open MeasureTheory

namespace HadamardCount.LatticePoints

universe u

/-- For `v > 0` and an integer `ℓ ≥ 1`, Lemma 2.2 gives a complex polynomial `P`
of degree at most `ℓ - 1`. The same polynomial works on any probability space for
every real random variable `X` with integrable `e^{tX}` and `E[e^{tX}] ≤ e^{vt²/2}`
for every real `t`.
The squared error `|e^{iX} - P(X)|²` is integrable. For every `ρ > 1`, its mean is
at most `e^{v(ρ-1)} ρ^{-ℓ} / (1 - ρ^{-1})`. -/
theorem exists_polynomial_approximation : ExistsPolynomialApproximation.{u} := by
  intro v hv ℓ _hℓ
  refine ⟨truncatedHermite v ℓ, truncatedHermite_natDegree_le v ℓ, ?_⟩
  intro Ω m μ pm X hX hmgf
  refine ⟨(mgf_character_approximation_mean_square μ X hX v hv hmgf ℓ 2 (by norm_num)).1, ?_⟩
  intro ρ hρ
  exact (mgf_character_approximation_mean_square μ X hX v hv hmgf ℓ ρ hρ).2

end HadamardCount.LatticePoints
