module

public import BHP3OrderedCells
public import Mathlib.LinearAlgebra.Dimension.Finrank

import BHC5RowIncidence
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! For the complex extension of the real rows, the reverse ordered
equation supplies the conjugate coefficient, NOT a conjugate unknown. -/

noncomputable section
open BHP3Rect
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Cyclo

variable {I : Type} [Fintype I]

/-- Choose the real part for false and the imaginary part for true. -/
def component : Bool → ℂ → ℝ
  | false, z => z.re
  | true, z => z.im

theorem real_components (a : I → ℂ) (x : I → ℝ) :
    (∑ j, a j * (x j : ℂ)) = 0 ↔ ∀ t : Bool, (∑ j, component t (a j) * x j) = 0 := by
  have re : (∑ j, a j * (x j : ℂ)).re = ∑ j, (a j).re * x j := by
    simp [Complex.re_sum, Complex.mul_re]
  have im : (∑ j, a j * (x j : ℂ)).im = ∑ j, (a j).im * x j := by
    simp [Complex.im_sum, Complex.mul_im]
  constructor
  · intro h t
    rw [h, Complex.zero_re] at re
    rw [h, Complex.zero_im] at im
    cases t
    · exact re.symm
    · exact im.symm
  · intro h
    exact Complex.ext (re.trans (h false)) (im.trans (h true))

theorem complex_components (a y : I → ℂ) :
    ((∑ j, a j * y j) = 0 ∧ (∑ j, conj (a j) * y j) = 0) ↔
      ∀ t : Bool, (∑ j, (component t (a j) : ℂ) * y j) = 0 := by
  have re : (2 : ℂ) * (∑ j, ((a j).re : ℂ) * y j) =
      (∑ j, a j * y j) + (∑ j, conj (a j) * y j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← add_mul, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
  have im : ((2 : ℂ) * Complex.I) * (∑ j, ((a j).im : ℂ) * y j) =
      (∑ j, a j * y j) - (∑ j, conj (a j) * y j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← sub_mul, Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  constructor
  · rintro ⟨h,k⟩ t
    rw [h, k, add_zero] at re
    rw [h, k, sub_zero] at im
    cases t
    · exact (mul_eq_zero.mp re).resolve_left two
    · exact (mul_eq_zero.mp im).resolve_left (mul_ne_zero two Complex.I_ne_zero)
  · intro h
    have hr : (∑ j, ((a j).re : ℂ) * y j) = 0 := h false
    have hi : (∑ j, ((a j).im : ℂ) * y j) = 0 := h true
    rw [hr, mul_zero] at re
    rw [hi, mul_zero] at im
    have eq := sub_eq_zero.mp im.symm
    rw [← eq, ← two_mul] at re
    have van := (mul_eq_zero.mp re.symm).resolve_left two
    exact ⟨van, eq.symm.trans van⟩

theorem real_dimension (H : Matrix I I ℂ) :
    Module.finrank ℝ (Numbered.rows Complex.ofRealHom H) =
    Module.finrank ℂ (Numbered.rows (RingHom.id ℂ) H) := by
  classical
  let a := fun i k j => H i j * conj (H k j)
  let w : Bool → I → I → I → ℝ := fun t i k j => component t (a i k j)
  refine transfer Complex.ofRealHom w _ _ ?_ ?_
  · intro X
    rw [all_rows]
    refine forall_congr' (fun i => forall_congr' (fun k => ?_))
    have eq := real_components (a i k) (fun j => X i j - X k j)
    simp only [Complex.ofReal_sub] at eq
    exact eq
  · intro Y
    rw [all_rows]
    constructor
    · intro h i k
      apply (complex_components (a i k) (fun j => Y i j - Y k j)).mp
      refine ⟨h i k, ?_⟩
      calc
        _ = -(∑ j, a k i j * (Y k j - Y i j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [a, map_mul, starRingEnd_self_apply]
          ring
        _ = 0 := by
          have opp : (∑ j, a k i j * (Y k j - Y i j)) = 0 := h k i
          rw [opp, neg_zero]
    · intro h i k
      exact ((complex_components (a i k) (fun j => Y i j - Y k j)).mpr (h i k)).1

end Butson.SheetMeasure.Cyclo
end
