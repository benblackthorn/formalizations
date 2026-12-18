module

public import ConductorDescent.Interval.Upper.Dominant

/-!
# Representing a signed row by three cycles
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

/-- The first block is punctured for a negative sum. For a positive
sum we keep the singleton outside all three blocks. -/
structure Triple (k : ℕ) (A : G → ℂ) where
  /-- Prime length of the first cycle before any puncture. -/
  q : ℕ
  /-- Prime length of the second cycle. -/
  r : ℕ
  /-- Prime length of the third cycle. -/
  s : ℕ
  /-- Rotation of the first cycle before any puncture. -/
  a : ℂ
  /-- Rotation of the second cycle. -/
  c : ℂ
  /-- Rotation of the third cycle. -/
  d : ℂ
  /-- Entries of the first cycle, with one occurrence of 1 removed for a negative row. -/
  X : Multiset ℂ
  /-- One for a negative row with a puncture and zero for a positive row with a singleton. -/
  e : ℕ
  qp : q.Prime
  rp : r.Prime
  sp : s.Prime
  qd : q ∣ k
  rd : r ∣ k
  sd : s ∣ k
  ha : a ∈ roots k
  hc : c ∈ roots k
  hd : d ∈ roots k
  layout :
    (e = 1 ∧ rowSum A = -1 ∧ cycleBag q a = {1} + X ∧
      rowBag A = X + (cycleBag r c + cycleBag s d)) ∨
    (e = 0 ∧ rowSum A = 1 ∧ X = cycleBag q a ∧
      rowBag A = {1} + (X + (cycleBag r c + cycleBag s d)))

namespace Triple

variable (w : Triple k A)

theorem mark : w.e = 0 ∨ w.e = 1 := w.layout.elim (fun h => .inr h.1) (fun h => .inl h.1)

theorem first : w.X ≤ cycleBag w.q w.a ∧ w.X.card + w.e = w.q := by
  rcases w.layout with ⟨e, _, eq, _⟩ | ⟨e, _, eq, _⟩
  · have len := congrArg Multiset.card eq
    rw [card_cycleBag, Multiset.card_add, Multiset.card_singleton] at len
    exact ⟨by rw [eq]; exact le_add_self, by omega⟩
  exact ⟨eq.le, by rw [eq, card_cycleBag, e, add_zero]⟩

theorem blocks : w.X + (cycleBag w.r w.c + cycleBag w.s w.d) ≤ rowBag A := by
  rcases w.layout with ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩
  · exact eq.ge
  rw [eq]
  exact le_add_self

theorem length : Fintype.card G + 2 * w.e = w.q + w.r + w.s + 1 := by
  have sz := w.first.2
  rcases w.layout with ⟨e, _, _, eq⟩ | ⟨e, _, _, eq⟩ <;>
    have h := congrArg Multiset.card eq <;>
    simp only [card_rowBag, Multiset.card_add, card_cycleBag, Multiset.card_singleton] at h <;>
    omega

end Triple

end ConductorDescent.Interval.Upper
