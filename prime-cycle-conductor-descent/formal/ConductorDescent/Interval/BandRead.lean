module

public import ConductorDescent.Interval.BandCheck

/-!
# Reading the arithmetic tests on the two actual rows

The first row and the second row use the same two grade
columns, with the lag adjusted by the chosen sign.
-/

public section

namespace ConductorDescent.Interval.Band

universe u v

open Boundary Finset
open scoped Classical

open Digits

variable {G : Type u} [Group G] [Fintype G] {a b : G → Fin 49}
  {ε : Bool} {π : G →* Nine.Three}

/-- Profile of the row with two zero slots. -/
@[expose]
noncomputable def left (π : G →* Nine.Three) (a : G → Fin 49) :=
  Third.read (table π (grade ∘ a)) shape.1

/-- Profile of the row with two slots at grade one. -/
@[expose]
noncomputable def right (π : G →* Nine.Three) (b : G → Fin 49) :=
  Third.read (table π (grade ∘ b)) shape.2

theorem read_large (h : Large (right π b)) :
    (∃ u, population π (source b) u = 6) ∧ (∀ v, 2 ≤ population π (target b) v) := by
  constructor
  · rcases h.1 with h | h | h
    · exact ⟨1,h⟩
    · exact ⟨Multiplicative.ofAdd 1,h⟩
    exact ⟨Multiplicative.ofAdd 2,h⟩
  intro y
  obtain ⟨z,rfl⟩ := Multiplicative.ofAdd.surjective y
  fin_cases z
  · exact h.2.1
  · exact h.2.2.1
  exact h.2.2.2

theorem read_total (h : Oriented a b shape ε) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) (i : Fin 3) :
    (∑ t with view π ε t = Multiplicative.ofAdd i, hits a b ε t) =
      amount (left π a) (right (view π ε) b) i := by
  have d := h.diagram n onto
  rw [total h, amount, left, right, Third.tally_read d.left first_valid,
    Third.tally_read d.right second_valid]

theorem read_limit (a : G → Fin 49) {t : G} {i : Fin 3}
    (pos : view π ε t = Multiplicative.ofAdd i) {drop : Bool}
    (small : drop = true → ¬ Big (view π ε) (source b) (target b) t) :
    hits a b ε t ≤ capacity (left π a) (right (view π ε) b) i drop := by
  have l := bound (S := source a) (T := target a) (drop := false)
    (fun h => False.elim (Bool.false_ne_true h)) ((twist ε π t).trans pos)
  have r := bound small pos
  have le := Nat.add_le_add l r
  fin_cases i <;> exact le

end ConductorDescent.Interval.Band
