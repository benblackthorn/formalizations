module

public import Order25LinesPhysical
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Verify the Gram and equivalence conditions after transposing a fifth-root matrix. -/

public section

namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (Axis Square Gram Butson PhysicalOrd)
open scoped ComplexConjugate

/-- Exchange the row and column of each entry of the complex matrix. -/
@[expose]
def flip (H : Square) : Square := fun i j => H j i

/-- Column Gram follows from the actual one-sided row condition on 25 labels. -/
theorem gram_flip {H : Square} (hr : Gram H) : Gram (flip H) := by
  let A : Matrix Axis Axis ℂ := Matrix.of H
  let n := (25 : ℂ)
  have hn : n ≠ 0 := by change (25 : ℂ) ≠ 0; norm_num
  let D : Matrix Axis Axis ℂ := Matrix.of fun i j => conj (A j i) * n⁻¹
  have had : A * D = 1 := by
    apply Matrix.ext
    intro i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ j, A i j * (conj (A k j) * n⁻¹)) = _
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    change (∑ j, H i j * conj (H k j)) * n⁻¹ = _
    rw [hr i k]
    by_cases p : i = k
    · rw [ite_eq_left p, ite_eq_left p]
      exact mul_inv_cancel₀ hn
    · rw [ite_eq_right p, ite_eq_right p, zero_mul]
  have hda : D * A = 1 := by
    have e := Matrix.nonsing_inv_mul A (Matrix.isUnit_det_of_right_inverse had)
    rw [Matrix.inv_eq_right_inv had] at e
    exact e
  intro i k
  have e := congrArg (fun X : Matrix Axis Axis ℂ => X k i) hda
  change (D * A) k i = (1 : Matrix Axis Axis ℂ) k i at e
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  change (∑ j, (conj (A j k) * n⁻¹) * A j i) = _ at e
  calc
    (∑ j, A j i * conj (A j k)) =
        (∑ j, (conj (A j k) * n⁻¹) * A j i) * n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm (conj (A j k) * n⁻¹) (A j i),
        ← mul_assoc (A j i) (conj (A j k)) n⁻¹,
        mul_assoc (A j i * conj (A j k)) n⁻¹ n, inv_mul_cancel₀ hn, mul_one]
    _ = _ := by
      rw [e]
      by_cases p : i = k
      · rw [ite_eq_left p.symm, ite_eq_left p, one_mul]
      · rw [ite_eq_right (Ne.symm p), ite_eq_right p, zero_mul]

theorem butson_flip {H : Square} (h : Butson H) : Butson (flip H) :=
  ⟨fun i j => h.1 j i,gram_flip h.2⟩

theorem ordinary_flip {H G : Square} (h : PhysicalOrd H G) :
    PhysicalOrd (flip H) (flip G) := by
  obtain ⟨R,S,a,b,ha,hb,e⟩ := h
  refine ⟨S,R,b,a,hb,ha,?_⟩
  intro i j
  change G j i = H (R j) (S i) * b i * a j
  rw [e, mul_right_comm]

end Order25.RowIncidence.Physical
