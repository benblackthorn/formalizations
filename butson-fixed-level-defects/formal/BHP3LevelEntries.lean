module

import BHP3StackCharacters
public import BHP3DefectActual
public import BHP3LiteralBH5

public section

/- Flatness, row orthogonality and the actual phase alphabet.
The first-column normalization is supplied for the printed E below. -/
namespace BHP3Rect.Level
open scoped ComplexConjugate
open Square Rows Stack

variable {I : Type}

/-- Apply the chosen additive character entrywise to the exponent matrix. -/
@[expose] noncomputable def entries (χ : Phase ℂ) (A : I → I → F) : Matrix I I ℂ :=
  Matrix.of fun i j => χ.val (A i j)

variable [Fintype I] [DecidableEq I]

theorem hadamard {χ : Phase ℂ} {A : I → I → F}
    (h : Balance χ A 1) (a : I) (ha : ∀ i, A i a = 0) :
    BH5 (entries χ A) := by
  refine ⟨?_,?_,fun i j => Spectrum.phase_five χ (A i j)⟩
  · intro i j
    change χ.val (A i j) * conj (χ.val (A i j)) = 1
    rw [phase_conj,← χ.add,add_neg_cancel,χ.zero]
  · intro i k
    have hn : (Fintype.card I : ℂ) ≠ 0 := by
      let : Nonempty I := ⟨a⟩
      exact Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    calc
      _ = (Fintype.card I : ℂ) * ∑ t : I, operator χ A 1 (i,a) (k,t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        simp only [entries,Matrix.of_apply,operator,rectangle,ha,add_zero,sub_zero,one_mul,
          phase_conj,← χ.add,← sub_eq_add_neg]
        rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
      _ = _ := by rw [h.row]; simp [mul_ite]

end BHP3Rect.Level
