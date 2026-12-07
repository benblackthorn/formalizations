/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Listing.Bareiss.BareissGaussJordan
public import HadamardCount.Listing.Bareiss.Cramer

/-!
# The invariant of Gauss-Jordan elimination

`entry G I h i j` is the content of the augmented table after the first `k` pivots of `I`. In
a processed row `i < k` it is the Cramer numerator `cramerCoeff`: the determinant of the pivot
block of the first `k` pivots with column `i` replaced by the input column `j` restricted to
those pivots. In an unprocessed row it is the bordered minor `singleMinor`. Both cases cover
the left block and the right block. If the current denominator is nonzero, `next_identity`
gives the exact quotient for each row other than the pivot row. It uses `coeff_step` in
processed rows and the Bareiss step in the other unprocessed rows. The next denominator
comes from `den_next`, and `pivot_same` shows that the pivot row stays unchanged.
-/

public section


noncomputable section
open scoped BigOperators Matrix
namespace HadamardCount.Listing.Bareiss
namespace GaussJordan
open Matrix
variable {m r k : ℕ} {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

theorem coeff_reindex (G : ZMat m m) (I : s → Fin m) (e : t ≃ s) (j : Fin m) (a : t) :
    cramerCoeff G (I ∘ e) j a = cramerCoeff G I j (e a) := by
  change ((G.submatrix I I).submatrix e e).cramer _ a = _
  rw [Matrix.cramer_submatrix_equiv]
  simp [cramerCoeff, Function.comp_def]

theorem single_reindex (G : ZMat m m) (I : s → Fin m) (e : t ≃ s) (i j : Fin m) :
    singleMinor G (I ∘ e) i j = singleMinor G I i j := by
  let f := Equiv.sumCongr e (Equiv.refl (Fin 1))
  unfold singleMinor
  rw [← Matrix.det_submatrix_equiv_self f (G.submatrix (append I i) (append I j))]
  congr 1
  ext x y
  cases x <;> cases y <;> rfl

/-- The update of a processed row at an older pivot `a`: the condensation identity for the
Cramer numerators when the pivot `u` is appended. The proof applies the old Cramer map to the
top block of the new Cramer equations, with no inverse and no division over `ℤ`. -/
theorem coeff_step (G : ZMat m m) (I : s → Fin m) (u j : Fin m) (a : s) :
    singleMinor G I u u * cramerCoeff G I j a - cramerCoeff G I u a * singleMinor G I u j =
      (G.submatrix I I).det * cramerCoeff G (append I u) j (Sum.inl a) := by
  let P := G.submatrix I I
  let Q := G.submatrix (append I u) (append I u)
  let v : s → ℤ := fun x => G (I x) j
  let w : s → ℤ := fun x => G (I x) u
  let rhs : s ⊕ Fin 1 → ℤ := fun x => G (append I u x) j
  let y : s → ℤ := fun x => Q.cramer rhs (Sum.inl x)
  let c := singleMinor G I u j
  have hlast : Q.cramer rhs (Sum.inr 0) = c := cramer_last G I u j
  have top : P *ᵥ y = Q.det • v - c • w := by
    ext x
    have H := congrFun (Matrix.mulVec_cramer Q rhs) (Sum.inl x)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Pi.smul_apply, smul_eq_mul] at H
    rw [hlast] at H
    change (∑ b, P x b * y b) + w x * c = Q.det*v x at H
    change (∑ b, P x b * y b) = Q.det*v x - c*w x
    linear_combination H
  have inv : P.cramer (P *ᵥ y) = P.det • y := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [top, map_sub, map_smul, map_smul] at inv
  have eq := congrFun inv a
  change Q.det*P.cramer v a-c*P.cramer w a = P.det*y a at eq
  change Q.det*P.cramer v a-P.cramer w a*c = P.det*y a
  simpa only [mul_comm c] using eq

/-- Prefix consisting of the first `k` pivot row indices of `I`. -/
@[expose] def take (I : Fin r → Fin m) (h : k ≤ r) : Fin k → Fin m := fun i => I (Fin.castLE h i)

/-- Determinant of the leading principal submatrix of `G` on the first `k` pivots of `I`. -/
@[expose] def den (G : ZMat m m) (I : Fin r → Fin m) (h : k ≤ r) : ℤ :=
  (G.submatrix (take I h) (take I h)).det

/-- Entry `(i, j)` of the augmented table after `k` pivots: `cramerCoeff` for processed rows
`i < k` and `singleMinor` for unprocessed rows. -/
@[expose] def entry (G : ZMat m m) (I : Fin r → Fin m) (h : k ≤ r) (i : Fin r) (j : Fin m) : ℤ :=
  if hi : i.val < k then cramerCoeff G (take I h) j ⟨i.val,hi⟩
  else singleMinor G (take I h) (I i) j

theorem take_succ (I : Fin r → Fin m) (h : k < r) :
    take I (show k+1≤r from h) ∘ (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k+1)) =
      append (take I h.le) (I ⟨k,h⟩) := by
  funext x
  rcases x with x|x
  · rfl
  · obtain rfl := Subsingleton.elim x 0
    rfl

theorem den_next (G : ZMat m m) (I : Fin r → Fin m) (h : k < r) :
    den G I (show k+1≤r from h) = singleMinor G (take I h.le) (I ⟨k,h⟩) (I ⟨k,h⟩) := by
  let J := take I (show k+1≤r from h)
  let e : Fin k ⊕ Fin 1 ≃ Fin (k+1) := finSumFinEquiv
  rw [den, ← Matrix.det_submatrix_equiv_self e (G.submatrix J J)]
  change (G.submatrix (J ∘ e) (J ∘ e)).det = _
  rw [show J ∘ e = _ from take_succ I h]
  rfl

theorem new_single (G : ZMat m m) (I : Fin r → Fin m) (h : k < r) (x j : Fin m) :
    singleMinor G (take I (show k+1≤r from h)) x j =
    singleMinor G (append (take I h.le) (I ⟨k,h⟩)) x j := by
  rw [← take_succ I h]
  exact (single_reindex _ _ _ _ _).symm

theorem new_coeff (G : ZMat m m) (I : Fin r → Fin m) (h : k < r) (j : Fin m)
    (a : Fin k ⊕ Fin 1) :
    cramerCoeff G (take I (show k+1≤r from h)) j (finSumFinEquiv a) =
    cramerCoeff G (append (take I h.le) (I ⟨k,h⟩)) j a := by
  rw [← take_succ I h]
  exact (coeff_reindex _ _ _ _ _).symm

theorem pivot_same (G : ZMat m m) (I : Fin r → Fin m) (h : k < r) (j : Fin m) :
    entry G I (show k+1≤r from h) ⟨k,h⟩ j = entry G I h.le ⟨k,h⟩ j := by
  simp only [entry, Nat.lt_succ_self, dite_true, Nat.lt_irrefl, dite_false]
  have e : (finSumFinEquiv (Sum.inr (0 : Fin 1)) : Fin (k+1))=⟨k,by omega⟩ := rfl
  rw [←e, new_coeff]
  exact cramer_last G (take I h.le) (I ⟨k,h⟩) j

theorem next_identity (G : ZMat m m) (I : Fin r → Fin m) (h : k < r)
    (i : Fin r) (hi : i.val ≠ k) (j : Fin m) (hd : den G I h.le ≠ 0) :
    entry G I h.le ⟨k,h⟩ (I ⟨k,h⟩) * entry G I h.le i j -
      entry G I h.le i (I ⟨k,h⟩) * entry G I h.le ⟨k,h⟩ j =
      den G I h.le * entry G I (show k+1≤r from h) i j := by
  simp only [entry, Nat.lt_irrefl, dite_false]
  by_cases hi0 : i.val < k
  · rw [dite_eq_left hi0, dite_eq_left hi0, dite_eq_left (show i.val<k+1 from by omega)]
    have e : (finSumFinEquiv (Sum.inl (⟨i.val,hi0⟩ : Fin k)) : Fin (k+1)) = ⟨i.val,
      by omega⟩ := rfl
    rw [←e, new_coeff]
    exact coeff_step _ _ _ _ _
  · rw [dite_eq_right hi0, dite_eq_right hi0, dite_eq_right (show ¬i.val<k+1 from by omega),
      new_single]
    exact step_identity _ _ _ _ _ hd

end GaussJordan
end HadamardCount.Listing.Bareiss
