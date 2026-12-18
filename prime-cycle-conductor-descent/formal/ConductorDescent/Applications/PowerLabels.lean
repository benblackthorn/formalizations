module

public import ConductorDescent.Applications.PhaseLabels

/-!
# Alphabet powers of the phase labels

At letters of order dividing five times m, all labels have order
dividing m. The statement includes the additional label one.
-/

public section

namespace ConductorDescent

variable {G : Type*} [Fintype G] {A B : G → ℂ} {m : ℕ}

private theorem one_row_power (ha : IsRow (5 * m) A) {z : ℂ}
    (hz : z ∈ labels A) : z ^ m = 1 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  rw [← pow_mul]
  cases i with
  | none => exact one_pow _
  | some x => exact ha x

theorem powers_of_labels (ha : IsRow (5 * m) A) (hb : IsRow (5 * m) B) :
    ∀ z ∈ labels A ∪ labels B, z ^ m = 1 := by
  intro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact one_row_power ha h
  exact one_row_power hb h

end ConductorDescent
