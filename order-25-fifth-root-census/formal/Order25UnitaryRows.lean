module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! For an arbitrary finite unitary matrix, the ordered row and column equations
are equivalent on the same array. The conjugation acts only on the matrix entries,
so the argument applies to the complexification and hence to real or rational input. -/
public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct

open Matrix
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem move_inverse {L R X Y : Matrix ι ι ℂ} (h : R * L = 1)
    (e : X * R = L * Y) : R * X = Y * L := by
  calc
    R * X = R * (X * R) * L := by rw [mul_assoc,mul_assoc X,h,mul_one]
    _ = R * (L * Y) * L := by rw [e]
    _ = Y * L := by rw [← mul_assoc R L,h,one_mul]

/-- No orthogonality of the velocity array or modulus restriction on its entries
is assumed. In the column equation the two column labels retain their order. -/
theorem unitary_rows_columns (U : Matrix ι ι ℂ) (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1)
    (V : ι → ι → ℂ) :
    (∀ i r, (∑ j, U i j * conj (U r j) * (V i j - V r j)) = 0) ↔
      (∀ i r, (∑ j, U j i * conj (U j r) * (V j i - V j r)) = 0) := by
  let Y : Matrix ι ι ℂ := Matrix.of fun i j => U i j * V i j
  let Z : Matrix ι ι ℂ := Matrix.of fun j i => conj (U i j) * V i j
  have rows (i r : ι) :
      (Y * Uᴴ) i r - (U * Z) i r =
        ∑ j, U i j * conj (U r j) * (V i j - V r j) := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change U i j * V i j * conj (U r j) -
      U i j * (conj (U r j) * V r j) = _
    ring
  have cols (i r : ι) :
      (Uᴴ * Y) r i - (Z * U) r i =
        ∑ j, U j i * conj (U j r) * (V j i - V j r) := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change conj (U j r) * (U j i * V j i) -
      conj (U j r) * V j r * U j i = _
    ring
  constructor
  · intro h i r
    have e : Y * Uᴴ = U * Z :=
      Matrix.ext fun a b => sub_eq_zero.mp ((rows a b).trans (h a b))
    have f : Uᴴ * Y = Z * U := move_inverse hl e
    rw [← cols i r,f,sub_self]
  · intro h i r
    have f : Uᴴ * Y = Z * U :=
      Matrix.ext fun b a => sub_eq_zero.mp ((cols a b).trans (h a b))
    have e : Y * Uᴴ = U * Z := (move_inverse hr f.symm).symm
    rw [← rows i r,e,sub_self]

end LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct
end
