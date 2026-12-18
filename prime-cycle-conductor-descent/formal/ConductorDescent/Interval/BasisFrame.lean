module

public import ConductorDescent.Interval.BasisRows
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Selection of independent comparisons

Replace coordinate rows until no further comparison can be included
with nonzero determinant. Previously selected rows are retained.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {R : Row I → Prop}
  {M : Matrix I I ℤ} {F : Finset I}

theorem replacement (M : Matrix I I ℤ) (i : I) (r : Row I) :
    (M.updateRow i r).det = eval r (fun j => M.adjugate j i) := by
  rw [← det_transpose, ← updateCol_transpose, ← cramer_apply,
    cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp [Matrix.mulVec_apply, dotProduct, eval, mul_comm]

/-- Free rows are the unreplaced coordinate equations. Every other row is a comparison. -/
structure Frame (R : Row I → Prop) (M : Matrix I I ℤ) (F : Finset I) : Prop where
  nz : M.det ≠ 0
  free : ∀ i ∈ F, M i = (1 : Matrix I I ℤ) i
  fixed : ∀ i ∉ F, R (M i)

/-- In a maximal frame, the adjugate columns corresponding to free rows solve all
comparisons. -/
structure Final (R : Row I → Prop) (M : Matrix I I ℤ) (F : Finset I) : Prop extends
    Frame R M F where
  solves : ∀ i ∈ F, ∀ r, R r → eval r (fun j => M.adjugate j i) = 0

theorem Frame.start (R : Row I → Prop) : Frame R 1 univ :=
  ⟨by simp, fun _ _ => rfl, fun i h => False.elim (h (mem_univ i))⟩

theorem Frame.step (h : Frame R M F) {i : I} {r : Row I} (hr : R r)
    (nz : (M.updateRow i r).det ≠ 0) : Frame R (M.updateRow i r) (F.erase i) := by
  refine ⟨nz, fun j hj => ?_, fun j hj => ?_⟩
  · rw [updateRow_ne (mem_erase.mp hj).1, h.free j (mem_erase.mp hj).2]
  by_cases eq : j = i
  · rwa [eq, updateRow_self]
  rw [updateRow_ne eq]
  exact h.fixed j (fun f => hj (mem_erase.mpr ⟨eq, f⟩))

theorem Frame.finish {M : Matrix I I ℤ} {F : Finset I} (h : Frame R M F) :
    ∃ N D, Final R N D ∧ D ⊆ F ∧ ∀ i ∉ F, N i = M i := by
  by_cases done : ∀ i ∈ F, ∀ r, R r → eval r (fun j => M.adjugate j i) = 0
  · exact ⟨M, F, ⟨h, done⟩, Subset.rfl, fun _ _ => rfl⟩
  push Not at done
  obtain ⟨i, hi, r, hr, nz⟩ := done
  rw [← replacement] at nz
  obtain ⟨N, D, f, sub, keep⟩ := Frame.finish (h.step hr nz)
  refine ⟨N, D, f, sub.trans (erase_subset _ _), fun j hj => ?_⟩
  rw [keep j (fun bad => hj (mem_erase.mp bad).2), updateRow_ne (ne_of_mem_of_not_mem hi hj).symm]
termination_by F.card
decreasing_by exact card_erase_lt_of_mem hi

end ConductorDescent.Interval.Basis
