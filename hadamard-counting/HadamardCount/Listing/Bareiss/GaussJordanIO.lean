/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.FromRows
public import HadamardCount.Listing.Bareiss.GaussJordanTable
public import HadamardCount.Listing.Bareiss.Returns

/-!
# Loading the augmented block and reading the coefficients

`initialGrid_returns` shows that the load `initialWord` fills a grid with the augmented
block `[G[I,I] | G[I,·]]`, and `finalVector_returns` that the read `finalWord` returns the
coefficient table, the right block in transposed order. With no pivot row the coefficient
table is empty.
-/

public section


namespace HadamardCount.Listing.Bareiss.GaussJordan
open Elimination

private theorem input_returns {m b : ℕ} (G : ZMat m m) (i j : Fin m) (h : (G i j).natAbs≤2^b) :
    ∃ v : Word b, Returns (inputWord G i.val j.val) v ∧ v.val=G i j := by
  refine ⟨⟨G i j,h⟩,?_,rfl⟩
  unfold inputWord; rw [dite_eq_left i.isLt,dite_eq_left j.isLt]
  exact Returns.instr _ _ _ (dite_eq_left h)

private theorem getRow_returns {m : ℕ} (rows : Array (Fin m)) (i : ℕ) (hi : i<rows.size) :
    Returns (getRow rows i) (pivotRow rows ⟨i,hi⟩) := by
  unfold getRow
  exact Returns.instr _ _ _ (by simp [hi,pivotRow])

theorem initialGrid_returns {m b : ℕ} (G : ZMat m m) (rows : Array (Fin m)) (hr : rows.size≤m)
    (hg : ∀ i j, (G i j).natAbs≤2^b) :
    ∃ X : Grid m b, Returns (grid rows.size (rows.size+m) (initialWord G rows)) X ∧
      Represents X rows.size (rows.size+m)
        (augmentedTable fun i j => G (pivotRow rows i) (augCol (pivotRow rows) j)) := by
  apply grid_preserves _ _ _ _ hr (by omega)
  intro i hi j hj
  let ri := pivotRow rows ⟨i,hi⟩
  let tag := (decide (j<rows.size),j-rows.size)
  have ht : Returns (instr 4 (fun _ => some (decide (j<rows.size),j-rows.size))) tag :=
    Returns.instr _ _ _ rfl
  by_cases h : j<rows.size
  · let rj := pivotRow rows ⟨j,h⟩
    obtain ⟨v,hv,he⟩ := input_returns G ri rj (hg _ _)
    refine ⟨v,?_,?_⟩
    · unfold initialWord
      apply Returns.bind (getRow_returns rows i hi)
      apply Returns.bind ht
      have hy : tag.1=true := by simp [tag,h]
      rw [ite_eq_left hy]
      exact Returns.bind (getRow_returns rows j h) hv
    · rw [augmented_at _ hi hj]; simpa only [augCol,dite_eq_left h] using he
  · have hcol : j-rows.size<m := by omega
    let rj : Fin m := ⟨j-rows.size,hcol⟩
    obtain ⟨v,hv,he⟩ := input_returns G ri rj (hg _ _)
    refine ⟨v,?_,?_⟩
    · unfold initialWord
      apply Returns.bind (getRow_returns rows i hi)
      apply Returns.bind ht
      have hy : tag.1≠true := by simp [tag,h]
      rw [ite_eq_right hy]
      exact hv
    · rw [augmented_at _ hi hj]; simpa only [augCol,dite_eq_right h] using he

/-- Entry `(i, a)` of the row-major coefficient table, for a row `i` of `G` and a pivot `a`, is
read from the augmented table at `(a, r + i)`, so the table is the right block transposed. -/
theorem finalVector_returns {m b r : ℕ} (X : Grid m b) (F : Fin m→Fin r→ℤ)
    (h : ∀ i a, ∃ z : Word b, Returns (X.read a.val (r+i.val)) z ∧ z.val=F i a) :
    ∃ v : Vector (Word b) (m*r), Returns (fill (finalWord X r) (m*r)) v ∧
      ∀ (i : Fin m) (a : Fin r), v[finProdFinEquiv (i,a)].val=F i a := by
  let P (o : ℕ) (z : Word b) := ∀ ho : o<m*r,
    z.val=F ((finProdFinEquiv (m:=m) (n:=r)).symm ⟨o,ho⟩).1
      ((finProdFinEquiv (m:=m) (n:=r)).symm ⟨o,ho⟩).2
  have step (o : ℕ) (ho : o<m*r) : ∃ z, Returns (finalWord X r o) z ∧ P o z := by
    let ij : Fin m × Fin r := finProdFinEquiv.symm ⟨o,ho⟩
    obtain ⟨z,hz,hval⟩ := h ij.1 ij.2
    refine ⟨z,?_,fun _ => hval⟩
    unfold finalWord
    apply Returns.bind (Returns.instr 4 _ (o/r,o%r) rfl)
    apply Returns.bind (Returns.instr 1 _ (r+o/r) rfl)
    exact hz
  obtain ⟨v,hv,hvals⟩ := fill_preserves (finalWord X r) P (m*r) step
  refine ⟨v,hv,?_⟩; intro i a
  let z : Fin (m*r) := finProdFinEquiv (i,a)
  have h0 := hvals z.val z.isLt z.isLt
  simpa only [z,Fin.eta,Equiv.symm_apply_apply,Fin.getElem_fin] using h0

end HadamardCount.Listing.Bareiss.GaussJordan
