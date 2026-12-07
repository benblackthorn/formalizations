/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Statements.Listing

/-!
# Reading the input array

The header cells hold the dimensions, alphabet and entry bound. The Gram entries follow
in row order and every later cell is zero.
-/

public section

namespace HadamardCount.Listing

variable {t : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : HadamardCount.ZMat t t)

@[simp] theorem inputArray_height : inputArray n D B G 0 = t := rfl

@[simp] theorem inputArray_width : inputArray n D B G 1 = n := rfl

@[simp] theorem inputArray_alphabet : inputArray n D B G 2 = D.position := rfl

@[simp] theorem inputArray_bound : inputArray n D B G 3 = B.elim (-1) (fun b => (b : ℤ)) := rfl

/-- The entry at row i and column j of the Gram matrix is in cell 4 + i * t + j. -/
@[simp] theorem inputArray_gram (i j : Fin t) :
    inputArray n D B G (4 + i.val * t + j.val) = G i j := by
  let a := 4 + i.val * t + j.val
  let k : Fin (t * t) := finProdFinEquiv (i, j)
  have hk : k.val = i.val * t + j.val := by
    change j.val + t * i.val = _
    ac_rfl
  have ha : a - 4 = k.val := by omega
  have hlt : a - 4 < t * t := by rw [ha]; exact k.isLt
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  have h2 : a ≠ 2 := by omega
  have h3 : a ≠ 3 := by omega
  change inputArray n D B G a = G i j
  simp only [inputArray, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    dite_eq_left hlt]
  rw [show (⟨a - 4, hlt⟩ : Fin (t * t)) = k from Fin.ext ha]
  simp [k]

end HadamardCount.Listing
