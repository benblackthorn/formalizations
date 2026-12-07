/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.Condensation
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bordered minors and the Bareiss step

`singleMinor G I i j` is the minor of `G` on the rows `I` with `i` appended and the columns
`I` with `j` appended. `step_identity` is Sylvester's identity in these terms, the Bareiss
step: when `det G[I,I] ≠ 0`, appending the pivot `k` gives
`M_I(k,k) M_I(i,j) - M_I(i,k) M_I(k,j) = det G[I,I] · M_{I+k}(i,j)`. With no pivot the
denominator is `1` and the bordered minors are the entries of `G` (`empty_den`,
`empty_cell`).
-/

public section


noncomputable section
namespace HadamardCount.Listing.Bareiss
open Matrix Elimination
variable {s : Type*} [Fintype s] [DecidableEq s] {m : ℕ}

/-- Extend an index map `I : s → Fin m` by appending one extra index `i`. -/
@[expose] def append (I : s → Fin m) (i : Fin m) : s ⊕ Fin 1 → Fin m :=
  Sum.elim I (fun _ => i)

/-- Minor of `G` on rows `I` bordered by `i` and columns `I` bordered by `j`. -/
@[expose] def singleMinor (G : ZMat m m) (I : s → Fin m) (i j : Fin m) : ℤ :=
  (G.submatrix (append I i) (append I j)).det

private def pairIndices (a b : Fin m) (i : Fin 2) : Fin m := if i=0 then a else b

private def flatten (s : Type*) : (s ⊕ Fin 1) ⊕ Fin 1 ≃ s ⊕ Fin 2 :=
  (Equiv.sumAssoc s (Fin 1) (Fin 1)).trans (Equiv.sumCongr (Equiv.refl s) finSumFinEquiv)

omit [Fintype s] [DecidableEq s] in
private theorem flatIndex (I : s → Fin m) (a b : Fin m) (z : (s ⊕ Fin 1) ⊕ Fin 1) :
    (Sum.elim I (pairIndices a b)) (flatten s z) = append (append I a) b z := by
  rcases z with x|x
  · rcases x with x|x
    · rfl
    · have hx : x=0 := Subsingleton.elim _ _
      subst x; rfl
  · have hx : x=0 := Subsingleton.elim _ _
    subst x; rfl

private theorem single_eq_border (G : ZMat m m) (I : s → Fin m) (R S : Fin 2 → Fin m)
    (i j : Fin 2) :
    singleMinor G I (R i) (S j) = border₁ (G.submatrix I I) (G.submatrix I S)
      (G.submatrix R I) (G.submatrix R S) i j := by
  apply congrArg Matrix.det
  apply Matrix.ext
  intro u v
  cases u <;> cases v <;> rfl

private theorem big_eq_minor (G : ZMat m m) (I : s → Fin m) (k i j : Fin m) :
    (fromBlocks (G.submatrix I I) (G.submatrix I (pairIndices k j))
      (G.submatrix (pairIndices k i) I) (G.submatrix (pairIndices k i) (pairIndices k j))).det =
    singleMinor G (append I k) i j := by
  have hb (R S : Fin 2 → Fin m) :
      fromBlocks (G.submatrix I I) (G.submatrix I S) (G.submatrix R I) (G.submatrix R S) =
        G.submatrix (Sum.elim I R) (Sum.elim I S) := by
    apply Matrix.ext; intro u v; cases u <;> cases v <;> rfl
  rw [hb,← Matrix.det_submatrix_equiv_self (flatten s)]
  apply congrArg Matrix.det
  apply Matrix.ext; intro u v
  change G (Sum.elim I (pairIndices k i) (flatten s u))
      (Sum.elim I (pairIndices k j) (flatten s v)) =
    _
  rw [flatIndex,flatIndex]; rfl

/-- With a nonsingular principal pivot block, the Bareiss cross-product
identity gives the bordered minors for the appended pivot. -/
theorem step_identity (G : ZMat m m) (I : s → Fin m) (k i j : Fin m)
    (hd : (G.submatrix I I).det ≠ 0) :
    singleMinor G I k k * singleMinor G I i j - singleMinor G I i k * singleMinor G I k j =
      (G.submatrix I I).det * singleMinor G (append I k) i j := by
  let R := pairIndices k i
  let S := pairIndices k j
  have h := (condensation_int (G.submatrix I I) (G.submatrix I S)
    (G.submatrix R I) (G.submatrix R S) hd).symm
  simp only [←single_eq_border] at h
  simpa only [R,S,pairIndices,ite_true,ite_eq_left rfl,ite_eq_right (by decide : (1 : Fin 2)≠0),
    big_eq_minor] using h

theorem empty_den (G : ZMat m m) (I : Fin 0 → Fin m) : (G.submatrix I I).det = 1 := by simp

theorem empty_cell (G : ZMat m m) (I : Fin 0 → Fin m) (i j : Fin m) :
    singleMinor G I i j = G i j := by
  simpa only [singleMinor,Matrix.submatrix_apply,append,Sum.elim_inr] using
    (Matrix.det_eq_elem_of_card_eq_one (A := G.submatrix (append I i) (append I j)) (by simp)
      (Sum.inr 0))

end HadamardCount.Listing.Bareiss
