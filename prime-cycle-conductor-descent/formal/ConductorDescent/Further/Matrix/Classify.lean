module

public import ConductorDescent.Further.Matrix.Coordinates

/-!
# Which comparisons meet both blocks?

A mixed comparison is detected by the endpoints of its two incidences,
even after removing the marked coordinates.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {l n : ℕ}


theorem mixed_iff (M : Comparisons (l+1) n) (j : Fin n) :
    part M false j ≠ 0 ∧ part M true j ≠ 0 ↔
    (M j).1.1 ≠ (M j).2.1 ∧ (M j).1.2.1 ≠ (M j).1.2.2 ∧
      (M j).2.2.1 ≠ (M j).2.2.2 := by
  unfold part side
  obtain ⟨⟨u, i, k⟩, v, p, q⟩ := M j
  cases u <;> cases v <;>
    simp [sub_eq_zero, coefficient_injective.eq_iff, and_comm, eq_comm]

theorem no_cross {M : Comparisons (l+1) n} (no : ¬HasCross M) (j : Fin n) :
    part M false j = 0 ∨ part M true j = 0 := by
  by_contra! h
  exact no ⟨j, (mixed_iff M j).mp h⟩

theorem cross {M : Comparisons (l+1) n} (yes : HasCross M) :
    ∃ j, row M j ≠ 0 ∧ part M false j ≠ 0 ∧ part M true j ≠ 0 := by
  obtain ⟨j, h⟩ := yes
  have both := (mixed_iff M j).mpr h
  exact ⟨j, fun z => both.1 (funext fun i => congrFun z (.inl i)), both⟩

end ConductorDescent.Further.Minors
