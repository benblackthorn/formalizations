module

public import ConductorDescent.Interval.FortyNineLoose

/-!
# The adjugate at determinant seven

The free columns solve all comparisons. Even without an
inverse determinant they recover seven times each input
coordinate from the chosen preimages.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

open Matrix

variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {x : I → Label k}
    {M : Matrix I I ℤ} {F : Finset I} {R : Row I → Prop}

theorem adjugate (h : Final R M F) (ok : ∀ r, R r → eval r x = 0)
    (lift : ∀ i, ∃ y, (7 : ℕ) • y = x i) (seven : M.det.natAbs = 7) :
    Generated 7 R ((7 : ℕ) • x) := by
  obtain ⟨a, sign⟩ : ∃ a : ℤ, a * M.det = 7 := by
    rcases show M.det = 7 ∨ M.det = -7 by omega with e | e
    · exact ⟨1, by omega⟩
    exact ⟨-1, by omega⟩
  choose y hy using lift
  let z (j : I) := if j ∈ F then (fun i => M.adjugate i j) else (0 : Row I)
  refine ⟨I, inferInstance, z, fun j => a • y j, fun j r hr => ?_, fun i => ?_⟩
  · by_cases hj : j ∈ F
    · rw [show z j = _ from ite_eq_left hj]
      exact h.solves j hj r hr
    simp [z, hj, eval]
  have target : ((7 : ℕ) • x) i = a • M.det • x i := by
    rw [Pi.smul_apply, ← mul_zsmul, sign]
    exact (natCast_zsmul _ _).symm
  rw [target, ← recover, smul_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ F
  · rw [h.free j hj, eval_at, show z j = _ from ite_eq_left hj]
    rw [smul_comm (7 : ℕ), smul_comm (7 : ℕ), hy, smul_comm]
  rw [ok _ (h.fixed j hj)]
  simp [z, hj]

end ConductorDescent.Interval.FortyNine
