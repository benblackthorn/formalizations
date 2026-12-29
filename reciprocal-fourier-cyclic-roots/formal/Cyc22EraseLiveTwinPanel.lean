module

public import Cyc22EraseLiveTwinMatch

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
  renaming K → Rim

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators

/-- Decision procedure for simultaneous dilation of a pair of suits. -/
scoped instance decSamePair (I H U V : Deck.Suit) :
    Decidable (SamePair I H U V) := by
  unfold SamePair
  infer_instance

/-- Decision procedure for coverage by the twin charts and stops. -/
scoped instance decCovered (t : Slot) (I H : Deck.Suit) :
    Decidable (Covered t I H) := by
  unfold Covered
  infer_instance

/-- Decision procedure for constancy of a twin coefficient array. -/
scoped instance decUniform (p : Deck.Roll) : Decidable (Tern.Uniform p) := by
  unfold Tern.Uniform
  infer_instance

/-- Decision procedure for the affine face residual test. -/
scoped instance decCheckAt (t : Slot) (i j : Fin 4) (d c : Key) :
    Decidable (checkAt t i j d c) := by
  unfold checkAt
  infer_instance

/-- Tests for all second faces and slopes at a fixed first face and translation. -/
abbrev RowTest (t : Slot) (c : Key) (i : Fin 4) :=
  ∀ (j : Fin 4) (d : Key), checkAt t i j d c

/-- Complete collection of first-face row tests at a given translation. -/
abbrev Panel (t : Slot) (c : Key) := ∀ i, RowTest t c i

theorem assemble (t : Slot) (c : Key)
    (a : RowTest t c 0) (b : RowTest t c 1)
    (d : RowTest t c 2) (e : RowTest t c 3) : Panel t c := by
  intro i
  rcases (by decide : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3) i with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact d
  · exact e

theorem all_shifts (t : Slot)
    (a : Panel t 0) (b : Panel t 1) (c : Panel t 2) (d : Panel t 3)
    (e : Panel t 4) (f : Panel t 5) (g : Panel t 6) (h : Panel t 7)
    (i : Panel t 8) (j : Panel t 9) (k : Panel t 10) : ∀ x, Panel t x := by
  intro x
  have digits : ∀ y : Key, y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨
      y=7 ∨ y=8 ∨ y=9 ∨ y=10 := by decide
  rcases digits x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h
  · exact i
  · exact j
  · exact k

theorem partitions (n : Rim) (a : Panel (n,0) 0)
    (b : Panel (n,1) 0) (c : Panel (n,2) 0) : ∀ j, Panel (n,j) 0 := by
  intro j
  rcases (by decide : ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2) j with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
