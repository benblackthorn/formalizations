/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.ListingElimination
public import HadamardCount.Listing.Bareiss.Geometry

/-!
# Elimination after the choice of the pivot rows

`PivotBasis A rows` says that the pivot rows are distinct, at most `m` and at most `n` in
number, and form a basis of the row span of `A` over `ℝ`. `proposeFromRows` is the part of
`propose` after the choice of the pivot rows, and `propose_eq_bind_fromRows` shows that
`propose` is `select` followed by it.
-/

public section

namespace HadamardCount.Listing.Bareiss
open Elimination

/-- Index of the `a`-th selected pivot row in `rows`. -/
@[expose] def pivotRow {m : ℕ} (rows : Array (Fin m)) (a : Fin rows.size) : Fin m := rows[a]

/-- Predicate that `rows` lists at most `m` and `n` distinct indices whose rows in `A` form a
basis of the real row span of `A`. -/
@[expose] def PivotBasis {m n : ℕ} (A : ZMat m n) (rows : Array (Fin m)) : Prop :=
  rows.size≤m ∧ rows.size≤n ∧ Function.Injective (pivotRow rows) ∧
    LinearIndependent ℝ (realRow A ∘ pivotRow rows) ∧
    ∀ i, realRow A i ∈ Submodule.span ℝ (Set.range (realRow A ∘ pivotRow rows))

theorem propose_eq_bind_fromRows {m : ℕ} (b n : ℕ) (G : ZMat m m) :
    propose b n G = (select (b:=b) n G >>= proposeFromRows b n G) := rfl

end HadamardCount.Listing.Bareiss
