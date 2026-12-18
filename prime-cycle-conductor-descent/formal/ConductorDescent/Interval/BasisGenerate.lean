module

public import ConductorDescent.Interval.BasisFrame

/-!
# Lifting along the free adjugate columns

The adjugate recovers the original labels up to the determinant. Bézout's
identity removes this factor, and a preimage of each free coordinate
under multiplication by the prime supplies the required coefficients.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {R : Row I → Prop}
  {M : Matrix I I ℤ} {F : Finset I} {k p : ℕ}

theorem recover {E : Type} [AddCommGroup E] (M : Matrix I I ℤ) (x : I → E) (i : I) :
    ∑ j, M.adjugate i j • eval (M j) x = M.det • x i := by
  calc
    _ = eval ((M.adjugate * M) i) x := by
      simp only [eval, Matrix.mul_apply, sum_smul, mul_zsmul, smul_sum]
      exact sum_comm
    _ = M.det • x i := by
      rw [adjugate_mul]
      change eval (M.det • (1 : Matrix I I ℤ) i) x = _
      rw [eval_smul, eval_at]

omit [DecidableEq I] in
private theorem inverse (d : ℤ) (hd : d.natAbs.Coprime k) :
    ∃ a : ℤ, ∀ y : Label k, a • d • y = y := by
  obtain ⟨a, b, e⟩ := Int.isCoprime_iff_gcd_eq_one.mpr
    (show d.gcd (k : ℤ) = 1 by rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]; exact hd.gcd_eq_one)
  refine ⟨a, fun y => ?_⟩
  have t := congrArg (fun n : ℤ => n • y) e
  simpa only [add_smul, mul_zsmul, natCast_zsmul, multiple, smul_zero,
    add_zero, one_smul] using t

theorem Frame.killed (h : Frame R M ∅) {x : I → Label k}
    (ok : ∀ r, R r → eval r x = 0) (i : I) : M.det • x i = 0 := by
  rw [← recover]
  exact sum_eq_zero fun j _ => by rw [ok _ (h.fixed j (notMem_empty j)), smul_zero]

theorem Final.generate (h : Final R M F) {x : I → Label k}
    (ok : ∀ r, R r → eval r x = 0) (lift : ∀ i, ∃ y, p • y = x i)
    (cop : M.det.natAbs.Coprime k) : Generated p R x := by
  obtain ⟨a, inv⟩ := inverse _ cop
  choose y hy using lift
  let z (j : I) := if j ∈ F then (fun i => M.adjugate i j) else (0 : Row I)
  refine ⟨I, inferInstance, z, fun j => a • y j, fun j r hr => ?_, fun i => ?_⟩
  · by_cases hj : j ∈ F
    · rw [show z j = _ from ite_eq_left hj]
      exact h.solves j hj r hr
    simp [z, hj, eval]
  conv_rhs => rw [← inv (x i), ← recover]
  rw [smul_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ F
  · rw [h.free j hj, eval_at, show z j = _ from ite_eq_left hj]
    rw [smul_comm p, smul_comm p, hy, smul_comm]
  rw [ok _ (h.fixed j hj)]
  simp [z, hj]

end ConductorDescent.Interval.Basis
