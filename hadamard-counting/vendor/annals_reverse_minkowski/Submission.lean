-- Proof comments revised for the Hadamard counting supplement.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import ChallengeDeps
public import Submission.OneDim
public import Submission.Prop72
/-!
# The reverse Minkowski theorem

This module proves Theorem 1.2 of Regev and Stephens-Davidowitz,
*A reverse Minkowski theorem* (DOI `10.4007/annals.2024.199.1.1`).
The Gaussian mass bound follows from the cases of dimensions zero and one
and the stable-lattice argument in higher dimensions. The Gaussian scale
is `1/20` in dimension zero, where Lean uses `Real.log 0 = 0`.

Katerina Hristova formalized the statement in
[AnnalsChallenge](https://github.com/ImperialCollegeLondon/AnnalsChallenge/blob/e32eb14/AnnalsChallenge/AnnalsOfMathematics/2024-199-1-ReverseMinkowski.lean).
LeanEval carries it in
[`Challenge.lean`](https://github.com/leanprover/lean-eval/blob/dd42cf4ae36899031a9c40768adac775734d11ed/generated/annals_reverse_minkowski/Challenge.lean)
as `theorem_1_2`. See `NOTICE` for the LeanEval copyright.
-/
@[expose] public section

open ReverseMinkowski
open Module Real Matrix
open scoped Real BigOperators

set_option autoImplicit false
variable {n : ℕ}
local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

namespace Submission

theorem theorem_1_2 (ℒ : Submodule ℤ ℝⁿ) [DiscreteTopology ℒ] (hℒ : IsZLattice ℝ ℒ)
    (h : ∀ ℒ' (_hℒℒ' : ℒ' ≤ ℒ) [DiscreteTopology ℒ'], determinant ℒ' ≥ 1) :
    let t : ℝ := 10 * (log n + 2)
    ρ (1 / t) ℒ ≤ 3 / 2 := by
  by_cases hn : n ≤ 1
  · exact OneDim.theorem_1_2_small hn ℒ hℒ h
  · -- Apply the canonical filtration and the stable-lattice mass bound.
    exact MainStable.theorem_1_2_large ℒ hℒ h

end Submission
