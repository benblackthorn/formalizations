module

public import BHP6PackedBinding
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.BigOperators.Fin

public section

namespace BHP6.SignedBase.Triangular

open Matrix
open BHP6.MarkedTraceInput

/-- Row or column index of the chosen order-21 submatrix. -/
abbrev Ix := Fin 21
/-- Integer matrices for the triangular determinant calculation. -/
abbrev Sq := Matrix Ix Ix ℤ
/-- Ordered row interchanges used to permute the evaluated submatrix. -/
abbrev Swaps := List (Ix × Ix)
/-- Encoded integer entries listed row by row. -/
abbrev Codes := List (List ℕ)
/-- Coefficient lists for entries of the triangular multiplier. -/
abbrev Digits := List (List (List ℤ))

/-- Apply the swaps in their recorded chronological order to the rows
of the original matrix. A later swap acts first on a final address. -/
@[expose] def address : Swaps → Ix → Ix
  | [] => id
  | p :: ps => fun i => Equiv.swap p.1 p.2 (address ps i)

/-- Determinant sign of the row interchanges, ignoring trivial swaps. -/
@[expose] def sense : Swaps → ℤ
  | [] => 1
  | p :: ps => if p.1 = p.2 then sense ps else -sense ps

private theorem det_address (A : Sq) (s : Swaps) :
    (A.submatrix (address s) id).det = sense s * A.det := by
  induction s generalizing A with
  | nil => simp [address, sense]
  | cons p ps ih =>
      change ((A.submatrix (Equiv.swap p.1 p.2) id).submatrix (address ps) id).det = _
      have one : (A.submatrix (Equiv.swap p.1 p.2) id).det =
          if p.1 = p.2 then A.det else -A.det := by
        by_cases h : p.1 = p.2
        · simp [h]
        · rw [ite_eq_right h, Matrix.det_permute, Equiv.Perm.sign_swap h]
          simp
      rw [ih, one, sense]
      by_cases h : p.1 = p.2 <;> simp [h]

/-- Short cache of the original chart. Its contents are never trusted:
each of the 441 entries is required to agree at its ordered address. -/
@[expose] def unpack : ℕ → ℤ
  | 1 => 1 + packedBase * packedBase
  | 2 => 1 - packedBase * packedBase
  | 3 => 2 * packedBase
  | 4 => -(1 + packedBase * packedBase)
  | 5 => -(1 - packedBase * packedBase)
  | 6 => -(2 * packedBase)
  | _ => 0

/-- Decode the array of integers representing the permuted matrix. -/
@[expose] def cached (c : Codes) : Sq :=
  Matrix.of fun i j => unpack ((c.getD i.val []).getD j.val 0)

/-- A proposed left multiplier. Only its lower triangle is read. The
entries are independent, short, ascending signed-base vectors. -/
@[expose] def factor (d : Digits) : Sq :=
  Matrix.of fun i j =>
    if i < j then 0 else atBase ((d.getD i.val []).getD j.val [])

/-- Entry of the matrix product with zero terms in the second factor omitted. -/
@[expose] def dotAt (L A : Sq) (i j : Ix) : ℤ :=
  (List.ofFn fun k : Ix => if A k j = 0 then 0 else L i k * A k j).sum

private theorem dotAt_eq (L A : Sq) (i j : Ix) :
    dotAt L A i j = (L * A) i j := by
  rw [dotAt, Fin.sum_ofFn, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : A k j = 0 <;> simp [h]

/-- Row agreement, nonzero diagonal and elimination below the diagonal. -/
abbrev Row (m : Mark) (p : Ix → Ix) (c : Codes) (d : Digits) (i : Ix) : Prop :=
  (∀ j, cached c i j = packedMatrix m (p i) j) ∧
  factor d i i ≠ 0 ∧
  ∀ j, j < i → dotAt (factor d) (cached c) i j = 0

/-- Product of the diagonal entries of the triangular multiplier. -/
@[expose] def low (d : Digits) : ℤ :=
  (List.ofFn fun i : Ix => factor d i i).prod

/-- Product of the diagonal entries after triangular elimination. -/
@[expose] def high (c : Codes) (d : Digits) : ℤ :=
  (List.ofFn fun i : Ix => dotAt (factor d) (cached c) i i).prod

/-- Division-free certificate for the original signed integer equality.
The order, the entire chart cache, every strict lower zero of the product,
all multiplier pivots and the final signed diagonal products are checked.
The data need not be the output of any particular elimination algorithm. -/
theorem checked (m : Mark) (s : Swaps) (p : Ix → Ix) (c : Codes) (d : Digits)
    (odd : sense s = -1)
    (perm : ∀ i, address s i = p i)
    (rows : ∀ i, Row m p c d i)
    (values : high c d = low d * (-packedTarget m)) :
    (packedMatrix m).det = packedTarget m := by
  have cache : cached c = (packedMatrix m).submatrix (address s) id := by
    apply Matrix.ext
    intro i j
    rw [Matrix.submatrix_apply, perm]
    exact (rows i).1 j
  have hl : (factor d).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [factor, hij]
  have hn : (factor d).det ≠ 0 :=
    (Matrix.IsLowerTriangular.det_ne_zero_iff hl).mpr (fun i => (rows i).2.1)
  have hu : (factor d * cached c).IsUpperTriangular := by
    intro i j hji
    rw [← dotAt_eq]
    exact (rows i).2.2 j hji
  have result : (factor d * cached c).det = (factor d).det * (-packedTarget m) := by
    rw [Matrix.det_of_isUpperTriangular hu, Matrix.det_of_isLowerTriangular _ hl]
    rw [high, low, Fin.prod_ofFn, Fin.prod_ofFn] at values
    simp_rw [dotAt_eq] at values
    exact values
  rw [Matrix.det_mul, cache, det_address, odd, neg_one_mul] at result
  simpa only [neg_inj] using mul_left_cancel₀ hn result

end BHP6.SignedBase.Triangular
