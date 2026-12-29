module

public import BHC5BalanceTensor
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! The ordered row inverse and its true inverse. Both transformations
are complex-linear; neither takes a conjugate of the unknown. -/

noncomputable section
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Physical

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Test the vector against the entrywise quotient of row `i` by each row. -/
@[expose] def readRow (H : Matrix I I ℂ) (i : I) (y : I → ℂ) (k : I) : ℂ :=
  ∑ j, H i j * conj (H k j) * y j

/-- Reconstruct a row by the conjugate quotient weights divided by the order. -/
@[expose] def synthRow (H : Matrix I I ℂ) (i : I) (z : I → ℂ) (j : I) : ℂ :=
  (Fintype.card I : ℂ)⁻¹ * ∑ k, H k j * conj (H i j) * z k

variable {H : Matrix I I ℂ}

theorem synth_read (h : Balanced H) (i : I) (y : I → ℂ) :
    synthRow H i (readRow H i y) = y := by
  funext j
  have n : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  unfold synthRow readRow
  calc
    _ = (Fintype.card I : ℂ)⁻¹ * (∑ l, H i l * conj (H i j) * y l *
        (∑ k, H k j * conj (H k l))) := by
      apply congrArg (fun x => (Fintype.card I : ℂ)⁻¹ * x)
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · have d : (∑ k, H k j * conj (H k j)) = (Fintype.card I : ℂ) := by
          simpa only [ite_true] using h.cols j j
        rw [d, h.flat, one_mul, mul_comm (y j), ← mul_assoc, inv_mul_cancel₀ n, one_mul]
      · intro l _ ne
        have d : (∑ k, H k j * conj (H k l)) = 0 := by
          simpa only [ite_eq_right (Ne.symm ne)] using h.cols j l
        rw [d, mul_zero]

theorem read_synth (h : Balanced H) (i : I) (z : I → ℂ) :
    readRow H i (synthRow H i z) = z := by
  funext k
  have n : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  unfold readRow synthRow
  calc
    _ = ∑ l, ((Fintype.card I : ℂ)⁻¹ * z l) *
        (∑ j, H l j * conj (H k j)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      calc
        _ = ((Fintype.card I : ℂ)⁻¹ * z l) * (H l j * conj (H k j)) *
            (H i j * conj (H i j)) := by ring
        _ = _ := by rw [h.flat, mul_one]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · have d : (∑ j, H k j * conj (H k j)) = (Fintype.card I : ℂ) := by
          simpa only [ite_true] using h.rows k k
        rw [d, mul_right_comm, inv_mul_cancel₀ n, one_mul]
      · intro l _ ne
        have d : (∑ j, H l j * conj (H k j)) = 0 := by
          simpa only [ite_eq_right ne] using h.rows l k
        rw [d, mul_zero]

end Butson.SheetMeasure.Physical
end
