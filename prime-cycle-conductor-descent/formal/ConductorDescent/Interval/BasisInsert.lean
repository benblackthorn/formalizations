module

public import ConductorDescent.Interval.BasisGenerate

/-!
# Forcing prescribed equations

A test vector annihilating the fixed rows, but not a new equation,
certifies that we may replace one more coordinate.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {R : Row I → Prop}
  {M : Matrix I I ℤ} {F : Finset I} {r : Row I}

theorem Frame.insert (h : Frame R M F) (hr : R r)
    (z : Row I) (ok : ∀ i ∉ F, eval (M i) z = 0) (active : eval r z ≠ 0) :
    ∃ i ∈ F, Frame R (M.updateRow i r) (F.erase i) := by
  suffices ∃ i ∈ F, eval r (fun j => M.adjugate j i) ≠ 0 by
    obtain ⟨i, hi, nz⟩ := this
    exact ⟨i, hi, h.step hr (by rwa [replacement])⟩
  by_contra! vanish
  have eq := eval_columns r (fun i j => M.adjugate j i) (fun i => eval (M i) z)
  rw [show (fun j => ∑ i, M.adjugate j i • eval (M i) z) = M.det • z from
    funext (recover M z)] at eq
  have e : eval r (M.det • z) = 0 := by
    rw [eq]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ F
    · rw [vanish i hi, zero_smul]
    rw [ok i hi, smul_zero]
  apply mul_ne_zero h.nz active
  simpa only [eval, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm M.det] using e

end ConductorDescent.Interval.Basis
