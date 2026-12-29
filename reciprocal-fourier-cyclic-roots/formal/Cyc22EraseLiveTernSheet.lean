module

public import Cyc22EraseLiveTernMatch

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators

/-- Decision procedure for matching a chart to a ticket and suits. -/
scoped instance decFits (t : Ticket) (I H : Deck.Suit) (s : Chart) :
    Decidable (Fits t I H s) := by
  unfold Fits
  infer_instance

/-- Decision procedure for coverage by a wide chart or stop. -/
scoped instance decCovered (t : Ticket) (I H : Deck.Suit) :
    Decidable (Covered t I H) := by
  unfold Covered
  infer_instance

/-- Decision procedure for constancy of a ternary-case coefficient array. -/
scoped instance decUniform (p : Deck.Roll) : Decidable (Uniform p) := by
  unfold Uniform
  infer_instance

/-- Decision procedure for the dilated face comparison. -/
scoped instance decTest (t : Ticket) (i j : Fin 4) (d : Key) :
    Decidable (testAt t i j d) := by
  unfold testAt
  infer_instance

/-- Face test for every second face and dilation at a fixed first face. -/
abbrev Sheet (t : Ticket) (i : Fin 4) := ∀ (j : Fin 4) (d : Key), testAt t i j d

theorem batch (t : Ticket) (a : Sheet t 0) (b : Sheet t 1) (c : Sheet t 2) (d : Sheet t 3) :
    ∀ i, Sheet t i := by
  intro i
  rcases (by decide : ∀ x : Fin 4, x=0 ∨ x=1 ∨ x=2 ∨ x=3) i with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d

/-- All first-face checks for a given band and triple split. -/
abbrev RingRow (n : Fin 4) (j : Fin 10) := ∀ i, Sheet (n,j) i

theorem join_row (n : Fin 4) (a : RingRow n 0) (b : RingRow n 1)
    (c : RingRow n 2) (d : RingRow n 3) (e : RingRow n 4) (f : RingRow n 5)
    (g : RingRow n 6) (h : RingRow n 7) (k : RingRow n 8) (l : RingRow n 9) :
    ∀ j, RingRow n j := by
  have cases10 : ∀ x : Fin 10,
      x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by decide
  intro j
  rcases cases10 j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h
  · exact k
  · exact l

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
