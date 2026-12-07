-- Modified for the Hadamard counting supplement to use direct proof imports.
-- Modified for the Hadamard counting supplement. Remove the full-rank witness `IsZLattice ℝ ℒ`
-- from `determinant_eq_sqrt_gram_of_basis`, `abs_det_basisMatrix_eq_det`, and
-- `det_basisMatrix_eq_one_or_neg_one_of_stable`.
-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.LatticeParam
public import Submission.StableLattices
public import Submission.Uncrossing

@[expose] public section

open Module Real Matrix
open Submission.LatticeParam
open scoped Real BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Bounded matrix representatives of stable lattices

The covolume of a full-rank lattice equals the absolute determinant of
any basis matrix. The proof identifies the transpose product of the
basis matrix with the Gram matrix of the basis.

A uniform bound on basis vector norms therefore gives stable lattices
representatives in a compact family of matrices with absolute determinant one.
-/

noncomputable section
namespace Submission.StableCompact

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The columns of a matrix, as vectors of `E` (column `i` has coordinates `A j i`). -/
def cols (A : Matrix (Fin m) (Fin m) ℝ) : Fin m → E :=
  fun i => WithLp.toLp 2 (fun j : Fin m => A j i)


/-- The columns of the basis matrix are the basis values themselves. -/
lemma cols_basisMatrix {ℒ : Submodule ℤ E} (b : Module.Basis (Fin m) ℤ ℒ) (i : Fin m) :
    cols (basisMatrix b) i = ((b i : ℒ) : E) := by
  ext j
  simp [cols, Submission.LatticeParam.basisMatrix]


/-- The transpose product `AᵀA` of the basis matrix is the Gram matrix
of the basis vectors. -/
lemma basisMatrix_transpose_mul_eq_gram {ℒ : Submodule ℤ E} (b : Module.Basis (Fin m) ℤ ℒ) :
    (basisMatrix b).transpose * basisMatrix b =
      Matrix.gram ℝ (fun i : Fin m => ((b i : ℒ) : E)) := by
  ext i j
  simp [Matrix.mul_apply, Submission.LatticeParam.basisMatrix, PiLp.inner_apply, mul_comm]

/-- `det(gram (values)) = (det (basisMatrix b))²`. -/
lemma det_gram_eq_det_basisMatrix_sq {ℒ : Submodule ℤ E} (b : Module.Basis (Fin m) ℤ ℒ) :
    (Matrix.gram ℝ (fun i : Fin m => ((b i : ℒ) : E))).det =
      ((basisMatrix b).det) ^ 2 := by
  have h := congrArg Matrix.det (basisMatrix_transpose_mul_eq_gram b)
  rw [Matrix.det_mul, Matrix.det_transpose] at h
  simpa [pow_two, mul_comm] using h.symm

/-- `det ℒ = √(det (gram of the values of any ℤ-basis b))` (full rank). -/
lemma determinant_eq_sqrt_gram_of_basis {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (b : Module.Basis (Fin m) ℤ ℒ) :
    ReverseMinkowski.determinant ℒ =
      Real.sqrt ((Matrix.gram ℝ (fun i : Fin m => ((b i : ℒ) : E))).det) := by
  classical
  have : Module.Free ℤ ℒ := instModuleFree_of_discrete_submodule ℒ
  have : Module.Finite ℤ ℒ := instModuleFinite_of_discrete_submodule ℒ
  exact Submission.Uncrossing.det_eq_sqrt_gram_any_basis (L := ℒ) b

/-- **Determinant bridge**: `|det (basisMatrix b)| = det ℒ` for any `ℤ`-basis of a
full-rank lattice. -/
theorem abs_det_basisMatrix_eq_det {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (b : Module.Basis (Fin m) ℤ ℒ) :
    |(basisMatrix b).det| = ReverseMinkowski.determinant ℒ := by
  classical
  have hdet : ReverseMinkowski.determinant ℒ =
      Real.sqrt ((Matrix.gram ℝ (fun i : Fin m => ((b i : ℒ) : E))).det) :=
    determinant_eq_sqrt_gram_of_basis b
  have hg0 : 0 ≤ (Matrix.gram ℝ (fun i : Fin m => ((b i : ℒ) : E))).det := by
    exact (Matrix.posSemidef_gram ℝ (fun i : Fin m => ((b i : ℒ) : E))).det_nonneg
  have hsq : (basisMatrix b).det ^ 2 = ReverseMinkowski.determinant ℒ ^ 2 := by
    calc
      (basisMatrix b).det ^ 2
          = (Matrix.gram ℝ (fun i : Fin m => ((b i : ℒ) : E))).det :=
            (det_gram_eq_det_basisMatrix_sq b).symm
      _ = (Real.sqrt ((Matrix.gram ℝ (fun i : Fin m => ((b i : ℒ) : E))).det)) ^ 2 :=
            (Real.sq_sqrt hg0).symm
      _ = ReverseMinkowski.determinant ℒ ^ 2 := by rw [hdet]
  have hpos : 0 < ReverseMinkowski.determinant ℒ := Submission.Uncrossing.det_pos (L := ℒ)
  have habs : |(basisMatrix b).det| = |ReverseMinkowski.determinant ℒ| :=
    (sq_eq_sq_iff_abs_eq_abs ((basisMatrix b).det) (ReverseMinkowski.determinant ℒ)).mp hsq
  rwa [abs_of_pos hpos] at habs

/-- For a stable lattice, the basis matrix of any `ℤ`-basis has determinant `±1`. -/
theorem det_basisMatrix_eq_one_or_neg_one_of_stable {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hSt : Submission.StableLattices.Stable ℒ)
    (b : Module.Basis (Fin m) ℤ ℒ) :
    (basisMatrix b).det = 1 ∨ (basisMatrix b).det = -1 := by
  classical
  have habs : |(basisMatrix b).det| = ReverseMinkowski.determinant ℒ :=
    abs_det_basisMatrix_eq_det b
  have h1 : |(basisMatrix b).det| = 1 := by
    rwa [Submission.StableLattices.det_eq_one_of_stable hSt] at habs
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1 with h | h
  · exact Or.inl h
  · exact Or.inr h

/-! ## Bounded representatives -/

/-- A uniform basis bound gives each stable full-rank lattice a matrix
representative with absolute determinant one and bounded column norms. -/
theorem stable_bounded_detOne_representative (C : ℝ)
    (hbasis : ∀ (ℒ : Submodule ℤ E) [DiscreteTopology ℒ],
      Submission.StableLattices.Stable ℒ → Module.finrank ℤ ℒ = m →
      ∃ b : Module.Basis (Fin m) ℤ ℒ,
        ∀ i : Fin m, ‖((b i : ℒ) : E)‖ ≤ C) :
    ∀ (ℒ : Submodule ℤ E) [DiscreteTopology ℒ],
      Submission.StableLattices.Stable ℒ → Module.finrank ℤ ℒ = m →
      ∃ A : Matrix (Fin m) (Fin m) ℝ,
        |A.det| = 1 ∧ (∀ i : Fin m, ‖cols A i‖ ≤ C) ∧
        latticeOfMatrix A = ℒ := by
  classical
  intro ℒ _hDT hSt hfin
  rcases hbasis ℒ hSt hfin with ⟨b, hbnd⟩
  refine ⟨basisMatrix b, ?_⟩
  constructor
  · rcases det_basisMatrix_eq_one_or_neg_one_of_stable (ℒ := ℒ) hSt b with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  · constructor
    · intro i
      have hcol : cols (basisMatrix b) i = ((b i : ℒ) : E) := cols_basisMatrix b i
      rw [hcol]
      exact hbnd i
    · exact latticeOfMatrix_basisMatrix b


end Submission.StableCompact
