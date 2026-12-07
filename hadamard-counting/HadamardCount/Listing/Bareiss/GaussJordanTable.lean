/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Data.Int.Basic

/-!
# The augmented table

`augCol I j` is the index of the input column behind column `j` of the augmented block
`[G[I,I] | G[I,·]]`: the pivot rows `I` first, then all `m` indices. `augmentedTable` extends
a table of `r` rows and `r + m` columns by zero to all indices.
-/

public section

namespace HadamardCount.Listing.Bareiss.GaussJordan
variable {m r : ℕ}

/-- The input index of column `j` of the augmented block: the pivot rows `I`, then all `m`
indices. -/
@[expose] def augCol (I : Fin r → Fin m) (j : Fin (r+m)) : Fin m :=
  if h : j.val<r then I ⟨j.val,h⟩ else ⟨j.val-r, by have := j.isLt; omega⟩

/-- Extend the finite table by zero. Its value at an in-bounds position
is the corresponding table entry. -/
@[expose] def augmentedTable (X : Fin r → Fin (r+m) → ℤ) (i j : ℕ) : ℤ :=
  if hi : i<r then if hj : j<r+m then X ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem augmented_at (X : Fin r → Fin (r+m) → ℤ) {i j : ℕ} (hi : i<r) (hj : j<r+m) :
    augmentedTable X i j = X ⟨i,hi⟩ ⟨j,hj⟩ := by simp [augmentedTable,hi,hj]

end HadamardCount.Listing.Bareiss.GaussJordan
