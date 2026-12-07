/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Listing.Bareiss.GaussJordanIO
import HadamardCount.Listing.Bareiss.GaussJordanLoop
public import HadamardCount.Listing.Bareiss.Returns
public import HadamardCount.Listing.Bareiss.Cramer
public import HadamardCount.Listing.Bareiss.FromRows

/-!
# Gauss-Jordan elimination returns the Cramer numerators

`proposeFromRows_returns`: from pivot rows that form a basis, the part of Bareiss elimination
after the choice of the pivot rows loads the augmented block, runs Gauss-Jordan elimination,
and returns the determinant of the pivot Gram matrix as denominator and the Cramer numerators
as coefficients, read from the right block in transposed order.
-/

public section


namespace HadamardCount.Listing.Bareiss
open Elimination

theorem proposeFromRows_returns {m n : ℕ} (A : ZMat m n) (rows : Array (Fin m))
    (H : PivotBasis A rows) :
    ∃ B : BareissRun m (coeffBits m n (gramBits (rowGram A))),
      Returns (proposeFromRows (coeffBits m n (gramBits (rowGram A))) n (rowGram A) rows) B ∧
      B.rows=rows ∧ B.den.val=((rowGram A).submatrix (pivotRow rows) (pivotRow rows)).det ∧
      ∀ i a, B.plan.coeff i a=cramerCoeff (rowGram A) (pivotRow B.rows) i a := by
  let G := rowGram A
  let I := pivotRow rows
  let b := gramBits G
  let w := coeffBits m n b
  have hbw : b≤w := by
    have h := Nat.le_mul_of_pos_left (b+m+2) (show 0<m+n+2 by omega)
    change b ≤ 4*(m+n+2)*(b+m+2)+4
    rw [Nat.mul_assoc 4 (m+n+2) (b+m+2)]; omega
  have hG (i j : Fin m) : (G i j).natAbs≤2^w :=
    (input_entry_fits G i j).trans (Nat.pow_le_pow_right (by decide) hbw)
  obtain ⟨X,hX,Xrep⟩ := GaussJordan.initialGrid_returns G rows H.1 hG
  obtain ⟨Y,hY,hd,Yrep⟩ := GaussJordan.loop_run A I H.1 H.2.2.2.1 X Xrep
  have hcells (i : Fin m) (a : Fin rows.size) : ∃ v : Word w,
      Returns (Y.1.read a.val (rows.size+i.val)) v ∧ v.val=cramerCoeff G I i a := by
    have hcol : rows.size+i.val<rows.size+m := by have := i.isLt; omega
    obtain ⟨v,read,he⟩ := Yrep.2.2 a.val a.isLt _ hcol
    have aug : GaussJordan.augCol I ⟨rows.size+i.val,hcol⟩=i := by
      have hj : ¬ (⟨rows.size+i.val,hcol⟩ : Fin (rows.size+m)).val < rows.size := by
        change ¬ rows.size+i.val<rows.size; omega
      unfold GaussJordan.augCol; rw [dite_eq_right hj]
      apply Fin.ext; change rows.size+i.val-rows.size=i.val; omega
    rw [GaussJordan.augmented_at _ a.isLt hcol] at he
    change v.val=cramerCoeff G I (GaussJordan.augCol I ⟨_,hcol⟩) a at he
    rw [aug] at he
    exact ⟨v,read,he⟩
  obtain ⟨V,hV,Veq⟩ := GaussJordan.finalVector_returns Y.1 (cramerCoeff G I) hcells
  let B : BareissRun m w := ⟨rows,H.1,Y.2,V⟩
  refine ⟨B,?_,rfl,hd,?_⟩
  · unfold proposeFromRows
    apply Returns.bind (Returns.check _ ⟨H.1,H.2.1⟩)
    apply Returns.bind hX
    apply Returns.bind hY
    apply Returns.bind hV
    exact Returns.pure B
  · intro i a
    exact Veq i a

end HadamardCount.Listing.Bareiss
