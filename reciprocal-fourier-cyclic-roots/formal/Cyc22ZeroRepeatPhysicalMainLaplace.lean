module

public import Cyc22ZeroRepeatThreePairedMain

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial Matrix

section Ring

variable {R : Type*} [CommRing R]

/-- The first three columns are fixed original H slots; only slots 3 and 4
are replaced by the two actual ordered short columns. -/
@[expose] def borderThree (H : Fin 3 → Fin 5 → R) (u v : Fin 5 → R) : Matrix (Fin 5) (Fin 5) R :=
  fun i j => (![H 0, H 1, H 2, u, v] : Fin 5 → Fin 5 → R) j i

private theorem borderThree_update_left (H : Fin 3 → Fin 5 → R) (u v : Fin 5 → R) :
    (borderThree H 0 v).updateCol 3 u = borderThree H u v := by
  apply Matrix.ext
  intro i j
  fin_cases j <;> rfl

private theorem borderThree_update_right (H : Fin 3 → Fin 5 → R) (u v : Fin 5 → R) :
    (borderThree H u 0).updateCol 4 v = borderThree H u v := by
  apply Matrix.ext
  intro i j
  fin_cases j <;> rfl

private theorem border_left_add (H : Fin 3 → Fin 5 → R) (u w v : Fin 5 → R) :
    (borderThree H (u+w) v).det = (borderThree H u v).det + (borderThree H w v).det := by
  rw [← borderThree_update_left H (u+w) v, Matrix.det_updateCol_add,
    borderThree_update_left, borderThree_update_left]

private theorem border_right_add (H : Fin 3 → Fin 5 → R) (u v w : Fin 5 → R) :
    (borderThree H u (v+w)).det = (borderThree H u v).det + (borderThree H u w).det := by
  rw [← borderThree_update_right H u (v+w), Matrix.det_updateCol_add,
    borderThree_update_right, borderThree_update_right]

private theorem border_left_smul (H : Fin 3 → Fin 5 → R) (a : R) (u v : Fin 5 → R) :
    (borderThree H (a • u) v).det = a * (borderThree H u v).det := by
  rw [← borderThree_update_left H (a • u) v, Matrix.det_updateCol_smul,
    borderThree_update_left]

private theorem border_right_smul (H : Fin 3 → Fin 5 → R) (a : R) (u v : Fin 5 → R) :
    (borderThree H u (a • v)).det = a * (borderThree H u v).det := by
  rw [← borderThree_update_right H u (a • v), Matrix.det_updateCol_smul,
    borderThree_update_right]

private theorem border_self (H : Fin 3 → Fin 5 → R) (u : Fin 5 → R) :
    (borderThree H u u).det = 0 := by
  apply Matrix.det_zero_of_column_eq (i := 3) (j := 4) (by decide)
  intro i
  rfl

private theorem border_swap (H : Fin 3 → Fin 5 → R) (u v : Fin 5 → R) :
    (borderThree H v u).det = -(borderThree H u v).det := by
  have h : (borderThree H u v).submatrix id (Equiv.swap 3 4) = borderThree H v u := by
    apply Matrix.ext
    intro i j
    fin_cases j <;> rfl
  rw [← h, Matrix.det_permute', Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
  simp

/-- Expand nine ordered terms; the repeated choices vanish and each reversed
choice contributes its signed partner on the very same ordered H columns. -/
theorem det_border_weighted_three (H N : Fin 3 → Fin 5 → R) (a b : Fin 3 → R) :
    (borderThree H (a 0 • N 0 + a 1 • N 1 + a 2 • N 2)
      (b 0 • N 0 + b 1 • N 1 + b 2 • N 2)).det =
      (a 0*b 1-a 1*b 0) * (borderThree H (N 0) (N 1)).det +
      (a 0*b 2-a 2*b 0) * (borderThree H (N 0) (N 2)).det +
      (a 1*b 2-a 2*b 1) * (borderThree H (N 1) (N 2)).det := by
  simp only [border_left_add, border_right_add, border_left_smul, border_right_smul,
    border_self]
  rw [border_swap H (N 0) (N 1), border_swap H (N 0) (N 2),
    border_swap H (N 1) (N 2)]
  ring

end Ring

/-- Original single short-column coefficient after substitution by S. The
exponent shift is 100 for each short column and two is its literal prefactor. -/
@[expose] noncomputable def physicalShortWeight (y n : F) : F[X] :=
  C (2 : F) * (expPoly8 1)^(100-y.val*n.val)

theorem physicalWeight_bracket (y₁ y₂ i j : F) :
    physicalShortWeight y₁ i * physicalShortWeight y₂ j -
      physicalShortWeight y₁ j * physicalShortWeight y₂ i =
      C (4 : F) * physicalShortAfter y₁ y₂ i j := by
  have exponent (y₁ y₂ i j : F) :
      (100-y₁.val*i.val)+(100-y₂.val*j.val) = pairedExponent y₁ y₂ i j := by
    have h₁ := physicalProduct_le_100 y₁ i
    have h₂ := physicalProduct_le_100 y₂ j
    unfold pairedExponent
    omega
  unfold physicalShortWeight physicalShortAfter
  rw [show C (4 : F) = C 2 * C 2 by rw [← map_mul]; congr 1]
  rw [show C (2 : F) * expPoly8 1^(100-y₁.val*i.val) *
      (C 2 * expPoly8 1^(100-y₂.val*j.val)) =
        C 2 * C 2 * (expPoly8 1^(100-y₁.val*i.val)*expPoly8 1^(100-y₂.val*j.val)) by ring,
    show C (2 : F) * expPoly8 1^(100-y₁.val*j.val) *
      (C 2 * expPoly8 1^(100-y₂.val*i.val)) =
        C 2 * C 2 * (expPoly8 1^(100-y₁.val*j.val)*expPoly8 1^(100-y₂.val*i.val)) by ring,
    ← pow_add, ← pow_add, exponent, exponent]
  ring

/-- Physical power column after substitution of the truncated exponential. -/
@[expose] noncomputable def physicalColumnAfter (z : Fin 5 → F) (n : F) : Fin 5 → F[X] :=
  fun i => (expPoly8 1)^((z i).val*n.val)

/-- Weighted sum of the three physical short columns after substitution. -/
@[expose] noncomputable def physicalShortColumnAfter (z : Fin 5 → F) (N : Fin 3 → F)
    (y : F) : Fin 5 → F[X] :=
  physicalShortWeight y (N 0) • physicalColumnAfter z (N 0) +
  physicalShortWeight y (N 1) • physicalColumnAfter z (N 1) +
  physicalShortWeight y (N 2) • physicalColumnAfter z (N 2)

/-- Bordered matrix with three ordinary columns and the substituted short columns. -/
@[expose] noncomputable def physicalMainMatrixAfter (z : Fin 5 → F) (H N : Fin 3 → F)
    (y₁ y₂ : F) : Matrix (Fin 5) (Fin 5) F[X] :=
  borderThree (physicalColumnAfter z ∘ H)
    (physicalShortColumnAfter z N y₁) (physicalShortColumnAfter z N y₂)

private theorem physicalBorder_long (z : Fin 5 → F) (H : Fin 3 → F) (i j : F) :
    borderThree (physicalColumnAfter z ∘ H) (physicalColumnAfter z i)
      (physicalColumnAfter z j) = physicalLongAfter z (pairedLongLabels H i j) := by
  apply Matrix.ext
  intro r c
  fin_cases c <;> rfl

/-- Exact Laplace/multilinear expansion for the same substituted original
main matrix, with the original H positions and y₁/y₂ order. -/
theorem physicalMain_det_three_pairs (z : Fin 5 → F) (H N : Fin 3 → F) (y₁ y₂ : F) :
    (physicalMainMatrixAfter z H N y₁ y₂).det = physicalPairedMainAfter z H N y₁ y₂ := by
  unfold physicalMainMatrixAfter physicalShortColumnAfter
  rw [det_border_weighted_three (physicalColumnAfter z ∘ H)
    (fun j => physicalColumnAfter z (N j)) (fun j => physicalShortWeight y₁ (N j))
    (fun j => physicalShortWeight y₂ (N j))]
  simp only [physicalWeight_bracket, physicalBorder_long, physicalPairedMainAfter,
    physicalPairMainAfter]
  ring

theorem physicalMain_X16 (z : Fin 5 → F) (H N : Fin 3 → F) (y₁ y₂ : F) :
    X^16 ∣ (physicalMainMatrixAfter z H N y₁ y₂).det - expPairedMainAfter z H N y₁ y₂ := by
  rw [physicalMain_det_three_pairs]
  exact physicalPairedMain_difference z H N y₁ y₂

end RF.CyclicRootRoles.At22.ZeroRepeat
