/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.PartialHadamard.Extension.GoodExtensionCount
public import HadamardCount.PartialHadamard.LowerFromExtension
public import HadamardCount.PartialHadamard.CriticalHeight
import HadamardCount.PartialHadamard.Survival.FromExtension

/-!
# Lemmas 4.2 and 4.3 along the row process, and the lower bound of Theorem 4.4(2)

`process_extension` applies Lemma 4.2 to the matrices that the row process reaches, and
`stopped_process_survival_of_nets` is Lemma 4.3 for any choice of the nets `𝒩_S`. With
them, `partial_hadamard_count_lower` is the lower bound of Theorem 4.4(2) with absolute
constants, and `entropy_tendsto_one` is its consequence that the normalized entropy of
`H(t, n)` tends to `1` when `t log n / n → 0`.
-/

public section

namespace HadamardCount.PartialHadamard

open Filter
open scoped BigOperators Topology

/-- Lemma 4.2 for the row process: for `n ≥ n₁ = 10^32`, `4 ∣ n` and `t ≤ c_* n / log n`,
where `c_*` is `cStar`, every good matrix of height `1 ≤ k ≤ t` that the process
reaches has at least `L_k` extensions (`extensionLowerBound (1/2) n k`) and satisfies both
moment bounds of Lemma 4.2(2). -/
theorem process_extension {n t : ℕ} (hn : 10^32 ≤ n) (h₄ : 4 ∣ n)
    (ht : (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ))
    (nets : SupportedNets n t) : ProcessExtensionHypotheses nets (extensionLowerBound (1/2) n) := by
  have hn0 : 0 < n := by norm_num at hn; omega
  have step (k : ℕ) (p : Path (Row n) k) (hk : 1 ≤ k) (hkt : k ≤ t)
      (hp : processValid k p) (hg : IsGood nets (matrixOfWords p)) :=
    good_extension_count_of_good (matrixOfWords p) hn (show 0 < k by omega) hkt h₄ ht hp.1
      (hp.2 (by omega)) nets hg
  constructor
  · intro k _ _
    exact extensionLowerBound_pos (1/2) hn0 k
  · intro k p hk hkt hp hg
    simpa only [extensionLowerBound, ite_eq_right (show k ≠ 0 by omega)] using
      (step k p hk hkt hp hg).1
  · intro k p hk hkt hp hg
    exact (step k p hk hkt hp hg).2.1
  · intro k p hk hkt hp hg
    exact (step k p hk hkt hp hg).2.2

/-- Lemma 4.3: in the same range, the probability that the row process reaches a matrix
that is not good by height `t` is at most `1/2`. -/
theorem stopped_process_survival_of_nets {n t : ℕ} (hn : 10^32 ≤ n) (h₄ : 4 ∣ n)
    (ht : (t : ℝ) ≤ cStar * (n : ℝ) / Real.log (n : ℝ))
    (nets : SupportedNets n t) :
    (∑ k ∈ Finset.range (t+1), lost (rowProcess nets).stopped k) ≤ 1/2 := by
  refine stopped_first_failure_mass_le_half ?_ ht nets _ (process_extension hn h₄ ht nets)
  unfold columnThreshold
  norm_num at hn ⊢
  omega

/-- The lower bound of Theorem 4.4(2): there are `0 < c_* < 2 log 2` and `C_* > 0` with
`H(t, n) ≥ 2^(tn - t(t - 1)/4 · log₂(πn/8) - C_*(t + t³/n))` whenever `4 ∣ n` and
`1 ≤ t ≤ c_* n / log n`. -/
theorem partial_hadamard_count_lower :
    ∃ cₛ Cₛ : ℝ, 0 < cₛ ∧ cₛ < 2 * Real.log 2 ∧ 0 < Cₛ ∧
      HasCountLower cₛ Cₛ := by
  exact partial_hadamard_count_lower_of_extension cStar (1/2) (10^32)
    (by norm_num [cStar]) (by norm_num)
    (fun _ _ hn h₄ _ ht nets => process_extension hn h₄ ht nets)

/-- Theorem 4.4(2): along sequences with `n → ∞`, `4 ∣ n` and `t ≥ 1`, the normalized
entropy of `H(t, n)` tends to `1` if `t log n / n → 0`. -/
theorem entropy_tendsto_one {n t : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h₄ : ∀ᶠ i in atTop, 4 ∣ n i) (ht : ∀ᶠ i in atTop, 1 ≤ t i)
    (hr : Tendsto (fun i => heightRate (t i) (n i)) atTop (𝓝 0)) :
    Tendsto (fun i => partialHadamardEntropy (t i) (n i)) atTop (𝓝 1) := by
  obtain ⟨c, C, hc, _, _, h⟩ := partial_hadamard_count_lower
  exact entropy_tendsto_one_of_lower hn h₄ ht hc h hr

end HadamardCount.PartialHadamard
