module

public import RFC2pNewtonRecurrence
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

namespace Legendre.Kary.Signed.C2pNewton

open scoped BigOperators

variable {R β : Type*} [CommRing R]

/-- Lower triangular evaluation matrix of the Newton basis. -/
@[expose] def triangle (n : ℕ) (x : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  fun i k => basis x (x i.val) k.val

/-- Block diagonal change from Newton coefficients to values on two node lists. -/
@[expose] def transfer (a b : ℕ) (x y : ℕ → R) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks (triangle a x) 0 0 (triangle b y)

/-- Power matrix on two node lists with the second block scaled by column. -/
@[expose] def raw (a b : ℕ) (x y : ℕ → R) (v : β → ℕ) (s : β → R) :
    Matrix (Fin a ⊕ Fin b) β R :=
  fun i j => Sum.elim (fun k : Fin a => x k.val ^ v j)
    (fun k : Fin b => y k.val ^ v j * s j) i

/-- Newton coefficients of the powers with the same second-block scaling. -/
@[expose] def normalized (a b : ℕ) (x y : ℕ → R) (v : β → ℕ) (s : β → R) :
    Matrix (Fin a ⊕ Fin b) β R :=
  fun i j => Sum.elim (fun k : Fin a => coeff x (v j) k.val)
    (fun k : Fin b => coeff y (v j) k.val * s j) i

/-- Both groups can be empty. A residue may occur in both groups. -/
theorem block_factorization (a b : ℕ) (x y : ℕ → R) (v : β → ℕ) (s : β → R) :
    raw a b x y v s = transfer a b x y * normalized a b x y v s := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp only [transfer, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact (expand_block x i (v j)).symm
  | inr i =>
    simp only [transfer, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    change y i.val ^ v j * s j =
      ∑ k : Fin b, basis y (y i.val) k.val * (coeff y (v j) k.val * s j)
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [expand_block]

/-- Degree index within either block. -/
@[expose] def degree {a b : ℕ} : Fin a ⊕ Fin b → ℕ :=
  Sum.elim Fin.val Fin.val

theorem triangle_lower (n : ℕ) (x : ℕ → R) :
    (triangle n x).IsLowerTriangular := by
  intro i k h
  exact basis_zero_above x i.val k.val h

theorem triangle_det (n : ℕ) (x : ℕ → R) :
    (triangle n x).det = ∏ i : Fin n, ∏ j ∈ Finset.range i.val, (x i.val - x j) :=
  Matrix.det_of_isLowerTriangular _ (triangle_lower n x)

theorem triangle_det_ne_zero [IsDomain R] (n : ℕ) (x : ℕ → R)
    (hx : Function.Injective (fun i : Fin n => x i.val)) :
    (triangle n x).det ≠ 0 := by
  rw [triangle_det]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hji := Finset.mem_range.mp hj
  intro he
  have e : i = ⟨j, hji.trans i.isLt⟩ := hx (sub_eq_zero.mp he)
  exact hji.ne (congrArg Fin.val e).symm

theorem transfer_det_ne_zero [IsDomain R] (a b : ℕ) (x y : ℕ → R)
    (hx : Function.Injective (fun i : Fin a => x i.val))
    (hy : Function.Injective (fun i : Fin b => y i.val)) :
    (transfer a b x y).det ≠ 0 := by
  rw [transfer, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero (triangle_det_ne_zero a x hx) (triangle_det_ne_zero b y hy)

theorem block_rank [IsDomain R] [Fintype β]
    (a b : ℕ) (x y : ℕ → R) (v : β → ℕ) (s : β → R)
    (hx : Function.Injective (fun i : Fin a => x i.val))
    (hy : Function.Injective (fun i : Fin b => y i.val)) :
    (raw a b x y v s).rank = (normalized a b x y v s).rank := by
  rw [block_factorization]
  exact Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (transfer_det_ne_zero a b x y hx hy)

end Legendre.Kary.Signed.C2pNewton
