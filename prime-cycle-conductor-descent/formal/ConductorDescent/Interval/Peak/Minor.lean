module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# The cross coefficient of a positive two by two matrix
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

namespace Full

open Matrix
open scoped Matrix ComplexOrder

variable {R : Matrix Bool Bool ℂ}

theorem scalar (h : R.PosSemidef) (i : Bool) : ((R i i).re : ℂ) = R i i := by
  have s := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).2
  exact Complex.ext rfl s

theorem cross (h : R.PosSemidef) :
    ‖R true false‖ ^ 2 ≤ (R true true).re * (R false false).re := by
  let s : Fin 2 → Bool := ![true,false]
  have b := (h.submatrix s).det_nonneg
  rw [Matrix.det_fin_two] at b
  change 0 ≤ R true true * R false false - R true false * R false true at b
  have flip : R false true = star (R true false) := (h.isHermitian.apply false true).symm
  rw [flip,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← scalar h true,
    ← scalar h false,← Complex.ofReal_mul] at b
  exact_mod_cast sub_nonneg.mp b

theorem midpoint (h : R.PosSemidef) :
    2 * ‖R true false‖ ≤ (R true true).re + (R false false).re := by
  have a := (Complex.nonneg_iff.mp (h.diag_nonneg (i := true))).1
  have b := (Complex.nonneg_iff.mp (h.diag_nonneg (i := false))).1
  have ab := cross h
  nlinarith [sq_nonneg ((R true true).re - (R false false).re)]

theorem paired {S : Matrix Bool Bool ℂ} (h : R.PosSemidef) (g : S.PosSemidef) :
    2 * (‖R true false‖ * ‖S true false‖) ≤
      (R true true).re * (S true true).re + (R false false).re * (S false false).re := by
  have nn (i : Bool) := mul_nonneg (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
    (Complex.nonneg_iff.mp (g.diag_nonneg (i := i))).1
  have eq := mul_le_mul (cross h) (cross g) (sq_nonneg _)
    ((sq_nonneg _).trans (cross h))
  nlinarith only [eq,nn true,nn false,
      sq_nonneg ((R true true).re * (S true true).re - (R false false).re * (S false false).re)]

end Full

end ConductorDescent.Interval.Peak
