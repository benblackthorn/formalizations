-- Modified for the Hadamard counting supplement to remove an unused quotient import.
-- Modified for the Hadamard counting supplement. Use the Mathlib coordinate formula for the inner product.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import ChallengeDeps
public import Submission.Commons.Lattice.Determinant.gram_det_independent

@[expose] public section

open Module MeasureTheory Metric
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace ENNReal NNReal Pointwise
set_option autoImplicit false

namespace Submission.DetQuot

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

noncomputable section


/-- The Gram matrix of the canonical `finBasis` equals `(B ℒ)ᵀ (B ℒ)`. -/
lemma gram_finBasis_eq_B {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] :
    (Matrix.of (fun i j : Fin (finrank ℤ ℒ) =>
      ⟪(((Module.finBasis ℤ ℒ) i : ℒ) : E), (((Module.finBasis ℤ ℒ) j : ℒ) : E)⟫_ℝ)) =
      (ReverseMinkowski.B ℒ).transpose * (ReverseMinkowski.B ℒ) := by
  ext i j
  dsimp [ReverseMinkowski.B]
  simp [PiLp.inner_apply, Matrix.mul_apply, mul_comm]

/-- **Gram bridge**: `ReverseMinkowski.determinant ℒ = √(det Gram(e))` for ANY `ℤ`-basis
`e` of `ℒ` (same index type as `finBasis`). -/
lemma determinant_eq_sqrt_gram {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    [Module.Free ℤ ℒ] [Module.Finite ℤ ℒ]
    (e : Module.Basis (Fin (finrank ℤ ℒ)) ℤ ℒ) :
    ReverseMinkowski.determinant ℒ =
      √((Matrix.of (fun i j : Fin (finrank ℤ ℒ) =>
        ⟪(((e i : ℒ) : E)), (((e j : ℒ) : E))⟫_ℝ)).det) := by
  classical
  dsimp [ReverseMinkowski.determinant]
  congr 1
  have h1 : ((ReverseMinkowski.B ℒ).transpose * (ReverseMinkowski.B ℒ)).det =
      (Matrix.of (fun i j : Fin (finrank ℤ ℒ) =>
        ⟪(((Module.finBasis ℤ ℒ) i : ℒ) : E), (((Module.finBasis ℤ ℒ) j : ℒ) : E)⟫_ℝ)).det := by
    rw [gram_finBasis_eq_B]
  rw [h1]
  have h2 := Commons.Lattice.Determinant.gram_det_independent (n := n)
    (m := finrank ℤ ℒ) (ℒ := ℒ) (Module.finBasis ℤ ℒ) e
  -- h2 : Gram(finBasis).det = Gram(e).det
  rw [h2]






end
end Submission.DetQuot
