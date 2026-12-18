module

public import ConductorDescent.SmallNorm.FivePartitions

/-!
# The three companions at order nineteen

Once a vanishing row is fixed, the first row has lengths five, seven,
seven. After a phase of the other row, its inventory is one of the
three forms distinguished by the literal or omitted seventh roots.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- The three physical inventories for the row of squared modulus two. -/
@[expose]
def NineteenCompanion (k : ℕ) (S : Finset (Fin 7)) (X : Multiset ℂ) : Prop :=
  (S.card = 3 ∧ ∃ Y, Two k 5 11 Y ∧ X = seventhBag S + Y) ∨
  (S.card = 4 ∧ ∃ Y, Three k 5 5 5 Y ∧ X = seventhBag S + Y) ∨
  (S.card = 4 ∧ ∃ b ∈ roots k, X = punctures 5 (seventhBag Sᶜ) + cycleBag 7 b)

/-- This reduction works on any group of order nineteen. -/
theorem nineteen_rows (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 19)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    Three k 5 7 7 (rowBag A) ∧ ∃ a ∈ roots k, ∃ S : Finset (Fin 7),
      SeventhPart S ∧ NineteenCompanion k S (rowBag (phase a B)) := by
  obtain ⟨_, layout, a, ha, S, part, rest⟩ := five_partitions ho least size.le pair zero
  have first : Three k 5 7 7 (rowBag A) := by
    have := card_rowBag A
    rcases layout with even | h | h | h
    · unfold FiveEven at even
      omega
    · omega
    · omega
    exact h.2
  refine ⟨first, a, ha, S, part, ?_⟩
  have len := card_rowBag (phase a B)
  have cases := part.size
  rcases rest with ⟨Y, h, eq⟩ | marked
  · rw [eq, Multiset.card_add, seventh_card] at len
    rcases h with h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exact .inl ⟨by omega, Y, h.2, eq⟩
    · exact .inr (.inl ⟨by omega, Y, h.2, eq⟩)
    omega
  rcases marked with h | ⟨four, b, hb, h | h⟩ | h
  · omega
  · omega
  · exact .inr (.inr ⟨four, b, hb, h.2⟩)
  omega

end ConductorDescent.SmallNorm
