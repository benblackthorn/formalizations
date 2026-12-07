/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.Minors
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The last Cramer numerator is a bordered minor

`cramer_last`: with the pivot `i` appended last to the pivot rows `J`, the Cramer numerator at
that pivot for column `j` is the bordered minor `singleMinor G J i j`.
-/

public section


noncomputable section
namespace HadamardCount.Listing.Bareiss
open Elimination Matrix
variable {s : Type*} [Fintype s] [DecidableEq s] {m : ℕ}

/-- With the pivot `i` appended last, the Cramer numerator at that pivot for column `j` is the
determinant of the block `G[J,J]` bordered by row `i` and column `j`. -/
theorem cramer_last (G : ZMat m m) (J : s → Fin m) (i j : Fin m) :
    ((G.submatrix (append J i) (append J i)).cramer (fun z => G (append J i z) j)) (Sum.inr 0) =
      singleMinor G J i j := by
  rw [Matrix.cramer_apply]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro a b
  cases b with
  | inl b => simp [Matrix.updateCol,Matrix.submatrix_apply,append]
  | inr b =>
    obtain rfl : b=0 := Subsingleton.elim _ _
    simp [Matrix.updateCol,Matrix.submatrix_apply,append]

end HadamardCount.Listing.Bareiss
