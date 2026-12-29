module

public import BHP8PeakBlocks
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin

public section

/- Algebra and entrywise continuity for three identical real rotation
   blocks inside the complex split space. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open Butson.EightMoment.Rotation (Mat)

theorem copies_one : copies 1 1 = 1 := by
  apply Matrix.ext
  intro i j
  by_cases e : i = j
  · subst j
    simp [copies]
  · rw [Matrix.one_apply, ite_eq_right e]
    by_cases h : i.1 = j.1
    · have k : i.2 ≠ j.2 := fun hk => e (Prod.ext h hk)
      simp [copies, Matrix.one_apply, h, k]
    · simp [copies, h]

theorem copies_mul (s t : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    copies (s*t) (A*B) = copies s A * copies t B := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have row (a : Fin 3) :
      (∑ b : Fin 3, copies s A i (a,b) * copies t B (a,b) j) =
        if i.1 = a then
          (if a = j.1 then ((s*t*(A*B) i.2 j.2 : ℝ) : ℂ) else 0)
        else 0 := by
    by_cases ha : i.1 = a
    · by_cases hb : a = j.1
      · simp only [copies, Matrix.of_apply, ite_eq_left ha, ite_eq_left hb, Matrix.mul_apply,
          Fin.sum_univ_three]
        push_cast
        ring
      · simp only [copies, Matrix.of_apply, ite_eq_left ha, ite_eq_right hb, mul_zero,
          Finset.sum_const_zero]
    · simp only [copies, Matrix.of_apply, ite_eq_right ha, zero_mul, Finset.sum_const_zero]
  simp_rw [row]
  rw [Fintype.sum_ite_eq]; rfl

theorem copies_cont {X : Type} [TopologicalSpace X] {s : X → ℝ}
    {A : X → Matrix (Fin 3) (Fin 3) ℝ} (hs : Continuous s) (ha : Continuous A) :
    Continuous (fun x => copies (s x) (A x)) := by
  apply continuous_matrix
  intro i j
  by_cases e : i.1 = j.1
  · simp only [copies, Matrix.of_apply, ite_eq_left e]
    exact Complex.continuous_ofReal.comp (hs.mul (ha.matrix_elem i.2 j.2))
  · simp only [copies, Matrix.of_apply, ite_eq_right e]
    exact continuous_const

/-- Integer sign given by the parity of the label modulo four. -/
private def intParity (k : Fin 4) : ℤ := if k = 0 ∨ k = 2 then 1 else -1

private theorem intParity_cast (k : Fin 4) : (intParity k : ℝ) = parity k := by
  unfold intParity parity
  split <;> norm_num

theorem parity_add (i j : Fin 4) : parity (i+j) = parity i * parity j := by
  have e : ∀ a b : Fin 4, intParity (a+b) = intParity a * intParity b := by decide
  rw [← intParity_cast, ← intParity_cast, ← intParity_cast, e, Int.cast_mul]

end Butson.EightMoment.PeakBridge
end
