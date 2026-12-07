-- Documentation revised for the Hadamard counting supplement.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Algebra.Module.ZLattice.Basic

@[expose] public section

/-!
# Definitions for the reverse Minkowski theorem

The Gaussian mass, basis matrix and lattice determinant are the quantities
used in Theorem 1.2 of Regev and Stephens-Davidowitz's *A reverse Minkowski
theorem* (DOI `10.4007/annals.2024.199.1.1`).

The definitions `ρ`, `B`, and `determinant` come from LeanEval's
[`ChallengeDeps.lean`](https://github.com/leanprover/lean-eval/blob/dd42cf4ae36899031a9c40768adac775734d11ed/generated/annals_reverse_minkowski/ChallengeDeps.lean).
They also appear in the
[AnnalsChallenge source file](https://github.com/ImperialCollegeLondon/AnnalsChallenge/blob/e32eb14/AnnalsChallenge/AnnalsOfMathematics/2024-199-1-ReverseMinkowski.lean),
which carries the notice “Copyright (c) 2026 Katerina Hristova. All rights reserved.”
See `NOTICE` for the LeanEval copyright.
-/

set_option autoImplicit false

namespace ReverseMinkowski

open Module Real Matrix

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- The Gaussian mass `ρ_s (ℒ)` is the function defined after the statement of Theorem 1.2. -/
noncomputable def ρ (s : ℝ) (ℒ : Submodule ℤ ℝⁿ) : ℝ := ∑' y : ℒ, rexp (- π * ‖y‖ ^ 2 / s ^ 2)

/-- For `ℤ`-lattice of rank `m`, define an `n × m` matrix whose columns are basis elements of `ℒ`.
-/
noncomputable def B (ℒ : Submodule ℤ ℝⁿ) [DiscreteTopology ℒ] :
    Matrix (Fin n) (Fin (finrank ℤ ℒ)) ℝ := (of fun i ↦ (finBasis ℤ ℒ) i).transpose

/-- The determinant of a `ℤ`-lattice of arbitrary rank is the square root of the determinant of
`B^T * B`, where `B`is the basis matrix defined above. -/
noncomputable def determinant (ℒ : Submodule ℤ ℝⁿ) [DiscreteTopology ℒ] : ℝ :=
  √ ((B ℒ).transpose * B ℒ).det



end ReverseMinkowski
