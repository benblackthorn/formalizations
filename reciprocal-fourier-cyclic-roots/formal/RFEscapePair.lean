module

public import RFChartOriginal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)

theorem sum_two (i : I) (hi : i ∈ D.R) (hne : i ≠ P.a)
    (f : I → ℂ) (h : ∀ j ∈ D.R, j ≠ i → j ≠ P.a → f j = 0) :
    ∑ j ∈ D.R, f j = f i + f P.a := by
  have hsub : ({i, P.a} : Finset I) ⊆ D.R := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · rw [Finset.mem_singleton.mp hj]
      exact P.anchor
  have hs : ∑ j ∈ ({i, P.a} : Finset I), f j = ∑ j ∈ D.R, f j := by
    apply Finset.sum_subset hsub
    intro j hj hn
    exact h j hj (fun e => hn (Finset.mem_insert.mpr (.inl e)))
      (fun e => hn (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr e))))
  rw [← hs, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]

/-- Two incident labels remain when testing against this deletion vector.
The second value is fixed by the special dependence, not by a limit. -/
theorem pair_vector (i : I) (hi : i ∈ D.R) (hne : i ≠ P.a) :
    ∃ y : E, D.row i y = 1 ∧ (∀ j ∈ D.R, j ≠ i → j ≠ P.a → D.row j y = 0) ∧
      D.w i + D.w P.a * D.row P.a y = 0 := by
  obtain ⟨y, hy⟩ := D.prescribe P.a P.anchor
    (fun j => if j = i then D.w i / D.c i else 0)
  have hone := (D.row_one i hi y).mpr ((hy i hi hne).trans (ite_eq_left rfl))
  have hoff (j : I) (hj : j ∈ D.R) (hji : j ≠ i) (hja : j ≠ P.a) :
      D.row j y = 0 := (D.row_zero j hj y).mpr ((hy j hj hja).trans (ite_eq_right hji))
  refine ⟨y, hone, hoff, ?_⟩
  have hs := sum_two P i hi hne (fun j => D.w j * D.row j y) (by
    intro j hj hji hja
    rw [hoff j hj hji hja, mul_zero])
  rwa [D.row_sum, hone, mul_one, eq_comm] at hs

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
