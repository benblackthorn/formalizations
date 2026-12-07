/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.FromRows

/-!
# Appending a pivot

Appending the pivot `k` to the array of pivot rows `xs` agrees with `append` on minors:
`pushed_det` shows that the new denominator is the pivot `singleMinor G xs k k`, and
`pushed_cell` that the bordered minors after the step are those of `append xs k`.
`idealTable G xs` is the table of the bordered minors `singleMinor G xs i j`, the contents
of the condensation table after the pivots `xs`.
-/

public section

noncomputable section
namespace HadamardCount.Listing.Bareiss
open Matrix Elimination
variable {m : ℕ}

/-- Equivalence identifying `Fin xs.size ⊕ Fin 1` with `Fin (xs.push k).size`. -/
@[expose] def pushedEquiv (xs : Array (Fin m)) (k : Fin m) :
    (Fin xs.size ⊕ Fin 1) ≃ Fin (xs.push k).size :=
  finSumFinEquiv.trans (finCongr (by simp))

theorem push_row (xs : Array (Fin m)) (k : Fin m) (a : Fin xs.size ⊕ Fin 1) :
    pivotRow (xs.push k) (pushedEquiv xs k a) = append (pivotRow xs) k a := by
  cases a with
  | inl i =>
    change (xs.push k)[i.val] = xs[i.val]
    exact Array.getElem_push_lt i.isLt
  | inr i =>
    obtain rfl : i=0 := Subsingleton.elim _ _
    change (xs.push k)[xs.size] = k
    exact Array.getElem_push_eq

theorem principal_reindex {u v : Type*} [Fintype u] [Fintype v] [DecidableEq u] [DecidableEq v]
    (G : ZMat m m) (I : u → Fin m) (J : v → Fin m) (e : u ≃ v) (he : ∀ a, J (e a)=I a) :
    (G.submatrix J J).det = (G.submatrix I I).det := by
  rw [← Matrix.det_submatrix_equiv_self e (G.submatrix J J)]
  apply congrArg Matrix.det; apply Matrix.ext
  intro a b; simp only [Matrix.submatrix_apply,he]

theorem minor_reindex {u v : Type*} [Fintype u] [Fintype v] [DecidableEq u] [DecidableEq v]
    (G : ZMat m m) (I : u → Fin m) (J : v → Fin m) (e : u ≃ v) (he : ∀ a, J (e a)=I a)
    (p q : Fin m) : singleMinor G J p q = singleMinor G I p q := by
  let ee := Equiv.sumCongr e (Equiv.refl (Fin 1))
  have h (k : Fin m) (a : u ⊕ Fin 1) : append J k (ee a) = append I k a := by
    cases a with
    | inl a => exact he a
    | inr _ => rfl
  unfold singleMinor
  rw [← Matrix.det_submatrix_equiv_self ee (G.submatrix (append J p) (append J q))]
  apply congrArg Matrix.det; apply Matrix.ext
  intro a b; simp only [Matrix.submatrix_apply,h]

theorem pushed_det (G : ZMat m m) (xs : Array (Fin m)) (k : Fin m) :
    (G.submatrix (pivotRow (xs.push k)) (pivotRow (xs.push k))).det =
    singleMinor G (pivotRow xs) k k :=
  principal_reindex G _ _ (pushedEquiv xs k) (push_row xs k)

theorem pushed_cell (G : ZMat m m) (xs : Array (Fin m)) (k i j : Fin m) :
    singleMinor G (pivotRow (xs.push k)) i j = singleMinor G (append (pivotRow xs) k) i j :=
  minor_reindex G _ _ (pushedEquiv xs k) (push_row xs k) i j

/-- Table of bordered minors `singleMinor G (pivotRow xs) i j` for `i, j < m`, padded with
`0` outside the `m × m` range. -/
@[expose] def idealTable (G : ZMat m m) (xs : Array (Fin m)) (i j : ℕ) : ℤ :=
  if hi : i<m then if hj : j<m then singleMinor G (pivotRow xs) ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem idealAt (G : ZMat m m) (xs : Array (Fin m)) (i j : Fin m) :
    idealTable G xs i.val j.val=singleMinor G (pivotRow xs) i j := by
  simp [idealTable,i.isLt,j.isLt]

end HadamardCount.Listing.Bareiss
