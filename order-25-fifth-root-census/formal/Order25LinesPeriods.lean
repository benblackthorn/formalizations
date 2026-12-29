module

public import Order25LinesCentral
import Order25LinesCyclicCore
import Order25LinesMirrorCore

/-! Give the period tests for reflection, doubling and translation. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

theorem mirror_total : Fintype.card (Roster mirror) = 15 := by
  have h := class_times_core mirror
  rw [core_mirror] at h
  apply mul_right_cancel₀ (by decide : (8 : ℕ) ≠ 0)
  exact h

theorem twice_total : Fintype.card (Roster twice) = 30 := by
  have h := class_times_core twice
  rw [core_twice] at h
  apply mul_right_cancel₀ (by decide : (4 : ℕ) ≠ 0)
  exact h

theorem advance_total : Fintype.card (Roster advance) = 24 := by
  have h := class_times_core advance
  rw [core_advance] at h
  apply mul_right_cancel₀ (by decide : (5 : ℕ) ≠ 0)
  exact h

/-- The square of the permutation fixes every label. -/
@[expose] def Period2 (r : Perm5) : Prop := ∀ s, r (r s) = s
/-- The fourth power of the permutation fixes every label. -/
@[expose] def Period4 (r : Perm5) : Prop := ∀ s, r (r (r (r s))) = s

theorem fourth_of_second {r : Perm5} (h : Period2 r) : Period4 r := by
  intro s
  rw [h (r (r s)),h s]

theorem mirror_tests {r : Perm5} (h : Opposite r) :
    r ≠ Equiv.refl _ ∧ Period2 r := by
  obtain ⟨j,hj⟩ := h
  constructor
  · intro e
    have he := hj 1
    rw [e,Equiv.refl_apply] at he
    exact (by decide : (1 : F) ≠ -1) (j.injective he)
  · intro s
    obtain ⟨x,rfl⟩ := j.surjective s
    rw [hj,hj]
    simp only [neg_neg]

theorem twice_tests {r : Perm5} (h : Quarter r) :
    ¬Period2 r ∧ Period4 r := by
  obtain ⟨j,hj⟩ := h
  constructor
  · intro e
    have he := e (j 1)
    rw [hj,hj] at he
    exact (by decide : (2 : F)*(2*1) ≠ 1) (j.injective he)
  · intro s
    obtain ⟨x,rfl⟩ := j.surjective s
    rw [hj,hj,hj,hj]
    exact congrArg j ((by decide : ∀ t : F, 2*(2*(2*(2*t)))=t) x)

theorem advance_test {r : Perm5} (h : Winds r) : ¬Period4 r := by
  obtain ⟨j,hj⟩ := h
  intro e
  have he := e (j 0)
  rw [hj,hj,hj,hj] at he
  exact (by decide : (0 : F)+1+1+1+1 ≠ 0) (j.injective he)

end LegendrePairs.Order25.Lines.Orbit
