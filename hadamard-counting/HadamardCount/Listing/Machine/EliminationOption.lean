/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Program.ListingElimination
public import Init.Data.Vector.OfFn

/-!
# Elimination with checked integer operations

The phases return an optional pivot plan. An out-of-range word, a bad index, an inexact
quotient or a failed certificate produces no plan.
-/

public section

namespace HadamardCount.Listing.Machine.EliminationOption

open Listing.Elimination

/-- Check a word against the coefficient bound. -/
@[expose] def word (b : ℕ) (z : ℤ) : Option (Word b) :=
  if h : z.natAbs ≤ 2^b then some ⟨z, h⟩ else none

/-- Read a dense grid at a checked row and column. -/
@[expose] def read {m b : ℕ} (A : Grid m b) (i j : ℕ) : Option (Word b) :=
  if h : i < A.rows ∧ j < A.cols ∧ i * A.cols + j < A.rows * A.cols then
    some (A.words.get ⟨i * A.cols + j, h.2.2⟩) else none

/-- Read an input entry and check its width. -/
@[expose] def inputWord {m : ℕ} (b : ℕ) (G : ZMat m m) (i j : ℕ) : Option (Word b) :=
  if hi : i < m then
    if hj : j < m then word b (G ⟨i, hi⟩ ⟨j, hj⟩) else none
  else none

/-- Construct a row-major grid of the given dimensions. -/
@[expose] def grid {m b : ℕ} (r c : ℕ) (entry : ℕ → ℕ → Option (Word b)) : Option (Grid m b) :=
  if h : r ≤ m ∧ c ≤ 2 * m then do
    let words ← Vector.ofFnM (n := r * c) fun i => entry (i.val / c) (i.val % c)
    pure ⟨r, c, h.1, h.2, words⟩
  else none

/-- Form one fraction-free update, checking that the quotient is exact and fits. -/
@[expose] def update {m b : ℕ} (A : Grid m b) (k : ℕ) (p d : Word b) (i j : ℕ) :
    Option (Word b) := do
  let x ← read A i j
  let a ← read A i k
  let c ← read A k j
  let z := p.val * x.val - a.val * c.val
  if d.val = 0 ∨ z % d.val ≠ 0 then none else word b (z / d.val)

/-- A negative diagonal entry rejects the plan, and a zero entry leaves the state as it is.
At a positive entry, both pivot count limits must allow another row and the Schur update
must succeed. The step then stores the update and appends the pivot row. -/
@[expose] def selectOne {m b : ℕ} (n : ℕ) (s : Schur m b) (k : Fin m) : Option (Schur m b) := do
  let p ← read s.table k k
  if p.val < 0 then none
  else if p.val = 0 then some s
  else if s.pivots.size < n ∧ s.pivots.size < m then
    let A ← grid m m (update s.table k p s.prev)
    pure ⟨A, p, s.pivots.push k⟩
  else none

/-- Select the pivot rows in order. -/
@[expose] def select {m : ℕ} (n b : ℕ) (G : ZMat m m) : Option (Array (Fin m)) := do
  let A ← grid m m (inputWord b G)
  let s ← (List.finRange m).foldlM (selectOne n) (⟨A, Word.one b, #[]⟩ : Schur m b)
  pure s.pivots

/-- Form the augmented grid on the selected rows. -/
@[expose] def proposalGrid {m : ℕ} (n b : ℕ) (G : ZMat m m) (rows : Array (Fin m)) :
    Option (Grid m b) :=
  if rows.size ≤ m ∧ rows.size ≤ n then
    grid rows.size (rows.size + m) fun i j => do
      let ri ← rows[i]?
      let c ← if j < rows.size then rows[j]?.map Fin.val else some (j - rows.size)
      inputWord b G ri.val c
  else none

/-- One fraction-free Gauss-Jordan step, with a positive pivot. -/
@[expose] def gaussJordanStep {m b : ℕ} (r : ℕ) (s : Grid m b × Word b) (k : Fin r) :
    Option (Grid m b × Word b) := do
  let p ← read s.1 k k
  if 0 < p.val then
    let A ← grid r (r + m) fun i j =>
      if i = k.val then read s.1 i j
      else if j = k.val then some (Word.zero b)
      else update s.1 k p s.2 i j
    pure (A, p)
  else none

/-- Reduce the augmented table and retain the final pivot. -/
@[expose] def gaussJordan {m b : ℕ} (r : ℕ) (A : Grid m b) :
    Option (Grid m b × Word b) :=
  (List.finRange r).foldlM (gaussJordanStep r) (A, Word.one b)

/-- Store the denominator and the coefficient block in plan order. -/
@[expose] def numerators {m b : ℕ} (rows : Array (Fin m)) (A : Grid m b) (d : Word b) :
    Option (BareissRun m b) :=
  if h : rows.size ≤ m then do
    let coeff ← Vector.ofFnM (n := m * rows.size) fun i =>
      read A (i.val % rows.size) (rows.size + i.val / rows.size)
    pure ⟨rows, h, d, coeff⟩
  else none

/-- Check one certificate equation, including each term and each partial sum. -/
@[expose] def certificateCell {m b : ℕ} (G : ZMat m m) (P : Plan m) (i j : Fin m) :
    Option Unit := do
  let gij ← word b (G i j)
  let lhs ← word b (P.den * gij.val)
  let terms ← (List.finRange P.r).mapM fun a => do
    let ga ← word b (G (P.row a) j)
    word b (P.coeff i a * ga.val)
  let rhs ← terms.reverse.foldlM (fun s w => word b (w.val + s.val)) (Word.zero b)
  if lhs.val = rhs.val then some () else none

/-- Check that the denominator is positive, the pivot count is at most `n`, and the pivot
rows are distinct. Check every certificate equation with the word bounds in `certificateCell`. -/
@[expose] def certificate {m b : ℕ} (n : ℕ) (G : ZMat m m) (A : BareissRun m b) :
    Option (Plan m) := do
  let P := A.plan
  if !(decide (0 < P.den ∧ P.r ≤ n)) then none else
    let _ ← (List.finRange P.r).forM fun i =>
      (List.finRange P.r).forM fun j =>
        if P.row i = P.row j ∧ i ≠ j then none else some ()
    let _ ← (List.finRange m).forM fun i =>
      (List.finRange m).forM fun j => certificateCell (b := b) G P i j
    pure P
/-- All entries of a successful option computation are its vector entries. -/
theorem ofFnM_some_iff {α : Type} {n : ℕ} (f : Fin n → Option α) (v : Vector α n) :
    Vector.ofFnM f = some v ↔ ∀ i : Fin n, f i = some (v.get i) := by
  induction n with
  | zero =>
    simp only [Vector.ofFnM_zero, pure, Option.some.injEq]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => (Vector.eq_empty (xs := v)).symm⟩
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    cases hpre : Vector.ofFnM (fun i : Fin n => f i.castSucc) with
    | none =>
      simp only [bind, Option.bind_none, reduceCtorEq, false_iff]
      intro h
      have hv := (ih (fun i : Fin n => f i.castSucc) (v.pop)).mpr
        (fun i => by
          rw [h i.castSucc]
          congr 1
          exact (Vector.getElem_pop ..).symm)
      rw [hpre] at hv
      cases hv
    | some u =>
      have hu := (ih _ _).mp hpre
      constructor
      · intro h i
        simp only [bind, Option.bind_some] at h
        cases hlast : f (Fin.last n) with
        | none => simp [hlast] at h
        | some a =>
          simp [hlast] at h
          subst v
          refine Fin.lastCases ?_ (fun j => ?_) i
          · change f (Fin.last n) = some ((u.push a)[n])
            rw [Vector.getElem_push_eq]
            exact hlast
          · change f j.castSucc = some ((u.push a)[j.val])
            rw [Vector.getElem_push_lt j.isLt]
            exact hu j
      · intro h
        have hv : u = v.pop := Option.some.inj
          (hpre.symm.trans ((ih _ _).mpr
            (fun i => by
              rw [h i.castSucc]
              congr 1
              exact (Vector.getElem_pop ..).symm)))
        subst u
        simp [h (Fin.last n), Vector.get]
        exact Vector.push_pop_back v



end HadamardCount.Listing.Machine.EliminationOption
