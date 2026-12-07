-- Modified for the Hadamard counting supplement. See PROVENANCE.md for the edits.
-- Modified for the Hadamard counting supplement to use notation for Euclidean space.
-- Redundant public imports removed for the Hadamard counting supplement.
-- Modified from the upstream source for Lean 4.36 module compatibility.

-- Modified for the Hadamard counting supplement. The coordinate and reindexing helpers and the
-- shifted-mass theorem omit the discreteness and full-rank instances.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.Analysis.Fourier.gaussian_shift_psf_matrix_le_correct
public import Submission.Commons.Lattice.PoissonSummation.lattice_psf

@[expose] public section

namespace Commons.Lattice.PoissonSummation

set_option autoImplicit false
open scoped BigOperators
open Module
open scoped RealInnerProductSpace InnerProductSpace

noncomputable section

/-! ## Coordinate machinery for a lattice with a `ℤ`-basis of coordinate matrix `A`

Throughout this section:
`E n = EuclideanSpace ℝ (Fin n)`, `ℒ ≤ E n` is an integer submodule,
`b : Basis (Fin n) ℤ ℒ` is a `ℤ`-basis and `A` is its canonical coordinate matrix
(`hAcoords : (((b j : ℒ) : E n) i) = A i j`).
We express each lattice point `b.equivFun.symm k` in canonical coordinates through the
matrix `A`, and reindex lattice sums by the bijection `b.equivFun.symm`. -/

local notation "lmassE" n:arg => EuclideanSpace ℝ (Fin n)

/-- The squared norm of a shifted lattice point expressed through the coordinate matrix. -/
lemma lmass_norm_sq_shift {n : ℕ} (ℒ : Submodule ℤ (lmassE n))
    (b : Basis (Fin n) ℤ ℒ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hAcoords : ∀ i j : Fin n, (((b j : ℒ) : lmassE n) i) = A i j)
    (k : Fin n → ℤ) (u : lmassE n) :
    ‖((b.equivFun.symm k : ℒ) : lmassE n) - u‖ ^ 2 =
      ∑ i : Fin n, (((A.mulVec (fun j : Fin n => (k j : ℝ))) i) - u i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i hi
  change ((((b.equivFun.symm k : ℒ) : lmassE n) - u) i) ^ 2 =
      (((A.mulVec (fun j : Fin n => (k j : ℝ))) i) - u i) ^ 2
  congr 1
  rw [WithLp.ofLp_sub]
  rw [Pi.sub_apply]
  rw [coord_latticeComb ℒ b A hAcoords k i]

/-- Reindexing the unshifted lattice Gaussian sum by the `ℤ`-basis. -/
lemma lmass_tsum_reindex_unshifted {n : ℕ} (ℒ : Submodule ℤ (lmassE n))
    (b : Basis (Fin n) ℤ ℒ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hAcoords : ∀ i j : Fin n, (((b j : ℒ) : lmassE n) i) = A i j)
    (s : ℝ) :
    (∑' y : ℒ, Real.exp (-Real.pi * ‖(y : lmassE n)‖ ^ 2 / s ^ 2)) =
      (∑' k : Fin n → ℤ, Real.exp (-Real.pi * (∑ i, (((A.mulVec (fun j : Fin n => (k j : ℝ))) i) ^ 2)) / s ^ 2)) := by
  let e : (Fin n → ℤ) ≃ ℒ := (b.equivFun.symm).toEquiv
  rw [← Equiv.tsum_eq (e := e)
    (f := fun y : ℒ => Real.exp (-Real.pi * ‖(y : lmassE n)‖ ^ 2 / s ^ 2))]
  apply tsum_congr
  intro k
  change Real.exp (-Real.pi * ‖((b.equivFun.symm k : ℒ) : lmassE n)‖ ^ 2 / s ^ 2) =
      Real.exp (-Real.pi * (∑ i, (((A.mulVec (fun j : Fin n => (k j : ℝ))) i) ^ 2)) / s ^ 2)
  congr 1
  rw [normSq_latticeComb ℒ b A hAcoords k]

/-- Reindexing the shifted lattice Gaussian sum by the `ℤ`-basis. -/
lemma lmass_tsum_reindex_shifted {n : ℕ} (ℒ : Submodule ℤ (lmassE n))
    (b : Basis (Fin n) ℤ ℒ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hAcoords : ∀ i j : Fin n, (((b j : ℒ) : lmassE n) i) = A i j)
    (s : ℝ) (u : lmassE n) :
    (∑' y : ℒ, Real.exp (-Real.pi * ‖(y : lmassE n) - u‖ ^ 2 / s ^ 2)) =
      (∑' k : Fin n → ℤ, Real.exp (-Real.pi * (∑ i, (((A.mulVec (fun j : Fin n => (k j : ℝ))) i) - u i) ^ 2) / s ^ 2)) := by
  let e : (Fin n → ℤ) ≃ ℒ := (b.equivFun.symm).toEquiv
  rw [← Equiv.tsum_eq (e := e)
    (f := fun y : ℒ => Real.exp (-Real.pi * ‖(y : lmassE n) - u‖ ^ 2 / s ^ 2))]
  apply tsum_congr
  intro k
  change Real.exp (-Real.pi * ‖((b.equivFun.symm k : ℒ) : lmassE n) - u‖ ^ 2 / s ^ 2) =
      Real.exp (-Real.pi * (∑ i, (((A.mulVec (fun j : Fin n => (k j : ℝ))) i) - u i) ^ 2) / s ^ 2)
  congr 1
  rw [lmass_norm_sq_shift ℒ b A hAcoords k u]

/-- **Shifted Gaussian mass of a lattice is maximized at zero shift (Banaszczyk).**

Let `ℒ ≤ E = EuclideanSpace ℝ (Fin n)` be a full-rank `ℤ`-lattice with `ℤ`-basis
`b : Basis (Fin n) ℤ ℒ` of canonical coordinate matrix `A` (hypothesis `hAcoords`), with
`A.det ≠ 0`.  Then for every `s > 0` and every shift vector `u : E`,

    ∑' y : ℒ, exp(-π·‖(y : E) - u‖²/s²)  ≤  ∑' y : ℒ, exp(-π·‖(y : E)‖²/s²).

The proof reindexes both sums by the integer coordinates of the lattice basis.
The shifted matrix Gaussian inequality then compares them. -/
theorem lattice_shifted_mass_le {n : ℕ} (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (b : Basis (Fin n) ℤ ℒ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (hAcoords : ∀ i j : Fin n, (((b j : ℒ) : EuclideanSpace ℝ (Fin n)) i) = A i j)
    (s : ℝ) (hs : 0 < s) (u : EuclideanSpace ℝ (Fin n)) :
    (∑' y : ℒ, Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin n)) - u‖ ^ 2 / s ^ 2)) ≤
      (∑' y : ℒ, Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 / s ^ 2)) := by
  rw [lmass_tsum_reindex_shifted ℒ b A hAcoords s u]
  rw [lmass_tsum_reindex_unshifted ℒ b A hAcoords s]
  exact Commons.Analysis.Fourier.gaussian_shift_psf_matrix_le_correct A hA s hs u

end

end Commons.Lattice.PoissonSummation
