-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Submission.Commons.Lattice.Counting.finite_sublattices_gram_le

@[expose] public section

open Module
open scoped BigOperators

set_option autoImplicit false

/-!
# Finitely many sublattices with bounded Gram determinant

Let `L` be a discrete full-rank integer lattice in a Euclidean space. Only finitely
many rank-`r` sublattices of `L` admit a generating family of `r` vectors whose
Gram determinant is at most `C ^ 2`.

A sublevel bound with at least one admissible sublattice lets one minimize the
Gram determinant over that finite sublevel. The finiteness theorem applies
`Commons.Lattice.Counting.finite_sublattices_gram_le` with bound `C ^ 2`.
-/

namespace Commons.Lattice.Minimizer

theorem finite_sublattices_det_le
    {n r : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] (C : ℝ) :
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin n)) | M ≤ L ∧
      Module.finrank ℤ M = r ∧
      (∃ w : Fin r → EuclideanSpace ℝ (Fin n),
        (∀ i : Fin r, w i ∈ M) ∧
        (∀ ⦃x⦄, x ∈ M → x ∈ Submodule.span ℤ (Set.range w)) ∧
        (Matrix.gram ℝ w).det ≤ C ^ 2)}.Finite := by
  simpa using
    (Commons.Lattice.Counting.finite_sublattices_gram_le (n := n) (r := r) (L := L) (X := C ^ 2))

end Commons.Lattice.Minimizer
