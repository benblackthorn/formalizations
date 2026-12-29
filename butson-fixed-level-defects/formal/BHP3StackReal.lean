module

import BHP3RowsFixed
public import BHP3StackParts

public section

/- The extension of the two real systems is precisely the SINGLE
complex fixed space, not its restriction of scalars. -/
namespace BHP3Rect.Stack
open Rows Square Full

variable {I : Type} [Fintype I] {χ : Phase ℂ} {A : I → I → F}

theorem via_real (χ : Phase ℂ) (A : I → I → F) (x : I × I → ℂ) :
    Valid χ A 1 x ↔ Satisfies (liftPart χ) A x := by
  rw [valid_one]
  constructor
  · intro h b i k
    have hr := difference χ A x i k
    rw [h,h,sub_self] at hr
    have r := (mul_eq_zero.mp hr.symm).resolve_left (two_ne_zero : (2 : ℂ) ≠ 0)
    cases b
    · exact r
    · have hi := restore χ A x i k
      rw [h,r,zero_add] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_right Complex.I_ne_zero
  · intro h i k
    rw [restore,h false i k,h true i k,zero_mul,add_zero]

theorem real_dimension [DecidableEq I] (h : Balance χ A 1) :
    Module.finrank ℝ (tangent Complex.ofRealHom χ A) =
      Module.finrank ℂ (still (action χ A 1)) := by
  apply descend Complex.ofRealHom χ A (parts χ) (still (action χ A 1))
  · intro x
    exact (via_real χ A _).trans (satisfies_map Complex.ofRealHom (parts χ) A x).symm
  · intro y
    rw [still_iff,← valid_iff h]
    exact via_real χ A y

end BHP3Rect.Stack
