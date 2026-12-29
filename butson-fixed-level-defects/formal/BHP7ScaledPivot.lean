module

public import BHP7PivotFrame
public import Mathlib.Data.Matrix.Mul

public section

/- N is a denominator-cleared inverse, with rows in pivot-column
   order and columns in pivot-row order. No right inverse is needed. -/
namespace Butson.EightGap.Spin.Scaled

variable {K J E : Type} [Field K] [Fintype J] [Fintype E] [DecidableEq E]
  {r d : ℕ}

/-- Assemble the pivot description using the inverse numerator divided by its scale. -/
noncomputable def frame (C : Matrix E (Fin r) K) (U : Matrix E (Fin d) K)
    (W : Matrix (Fin r) E K) (V : Matrix (Fin d) E K)
    (R : Matrix (Fin r) J K) (N : Matrix (Fin r) (Fin r) K) (m : K) :
    PivotFrame K J E r d :=
  ⟨C, U, W, V, m⁻¹ • (N * R)⟩

theorem pass (B : Matrix J E K)
    (C : Matrix E (Fin r) K) (U : Matrix E (Fin d) K)
    (W : Matrix (Fin r) E K) (V : Matrix (Fin d) E K)
    (R : Matrix (Fin r) J K) (N : Matrix (Fin r) (Fin r) K) (m : K)
    (hm : m ≠ 0)
    (vu : V * U = 1) (vc : V * C = 0) (cover : U * V + C * W = 1)
    (pivot : N * (R * B * C) = m • (1 : Matrix (Fin r) (Fin r) K))
    (schur : m • (B * U) = B * C * (N * (R * B * U))) :
    (frame C U W V R N m).Pass B := by
  refine ⟨vu, vc, cover, ?_, ?_⟩
  · change (m⁻¹ • (N * R)) * B * C = 1
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc N R B,
      Matrix.mul_assoc N (R * B) C, pivot, smul_smul, inv_mul_cancel₀ hm, one_smul]
  · change B * U = B * C * ((m⁻¹ • (N * R)) * B * U)
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc N R B,
      Matrix.mul_assoc N (R * B) U, Matrix.mul_smul, ← schur,
      smul_smul, inv_mul_cancel₀ hm, one_smul]

end Butson.EightGap.Spin.Scaled
