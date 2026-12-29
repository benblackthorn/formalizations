module

public import BHRamificationSeedStatement

import BHSeedScalar
import BHC5LiteralClock

public section

noncomputable section

namespace BHRamification

open BHPrintedPair.P8 (base positive table)
open Butson.SheetMeasure.Partial (tone_neg)
open Butson.FourierLetter (tone tone_add)
open Eighth (square fourth)
open scoped ComplexConjugate

private theorem power (i j : Fin 6) :
    frame base i j =
      positive 8 ^ (table (rows i) (cols j) + (-table (rows i) 2)).val := by
  have hz : IsPrimitiveRoot (positive 8) 8 := Complex.isPrimitiveRoot_exp 8 (by decide)
  change tone (positive 8) (table (rows i) (cols j)) *
      conj (tone (positive 8) (table (rows i) 2)) = tone (positive 8) _
  rw [tone_neg hz, tone_add hz]

private theorem sixth : positive 8 ^ 6 = -Complex.I := by
  rw [show 6 = 4 + 2 by rfl, pow_add, fourth, square, neg_one_mul]

private theorem corner_frame : block (frame base) false false = corner z0 := by
  ext i j
  rw [block, Matrix.of_apply, power]
  fin_cases i <;> fin_cases j <;> first | rfl | exact square | exact fourth | exact sixth

private theorem side_frame (h : (fun j => mate z0 (x0 j)) =
    ![-Complex.I,-Complex.I,Complex.I]) :
    block (frame base) false true = side z0 x0 := by
  rw [side,h]
  ext i j
  rw [block, Matrix.of_apply, power]
  fin_cases i <;> fin_cases j <;> first | rfl | exact square | exact fourth | exact sixth

private theorem bottom_frame (h : (fun j => mate (tr z0) (p0 j)) =
    ![Complex.I,Complex.I,-Complex.I]) :
    block (frame base) true false = (side (tr z0) p0).transpose := by
  rw [side,h]
  ext i j
  rw [block, Matrix.of_apply, power]
  fin_cases i <;> fin_cases j <;> first | rfl | exact square | exact fourth | exact sixth

private theorem corner_det : ‖(corner z0).det‖ ^ 2 = 4 := by
  have d : (corner z0).det = -2 * positive 8 ^ 3 := by
    simp [Matrix.det_fin_three, corner, z0]
    ring
  have e : ‖positive 8‖ = 1 := by simp [positive, Complex.norm_exp]
  rw [d, norm_mul, norm_pow, e]
  norm_num

private theorem side_det (h : (fun j => mate z0 (x0 j)) =
    ![-Complex.I,-Complex.I,Complex.I]) : ‖(side z0 x0).det‖ ^ 2 = 8 := by
  have d : (side z0 x0).det = 2 - 2 * Complex.I := by
    rw [side,h]
    simp [Matrix.det_fin_three, x0]
    ring
  rw [d, ← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply]

private theorem bottom_det (h : (fun j => mate (tr z0) (p0 j)) =
    ![Complex.I,Complex.I,-Complex.I]) : ‖(side (tr z0) p0).det‖ ^ 2 = 8 := by
  have d : (side (tr z0) p0).det = -2 - 2 * Complex.I := by
    rw [side,h]
    simp [Matrix.det_fin_three, p0]
    ring
  rw [d, ← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply]

/-- Substitution in the prescribed frame, with the two companion lists as inputs. -/
theorem frameAnswer : frameTests := by
  intro a b
  have h := corner_det
  have k := side_det a
  have l := bottom_det b
  refine ⟨corner_frame,side_frame a,bottom_frame b,h,k,l,?_,?_,?_⟩
  · intro e
    norm_num [e] at h
  · intro e
    norm_num [e] at k
  · intro e
    norm_num [e] at l

end BHRamification
end
