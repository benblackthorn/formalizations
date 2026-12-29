module

public import Cyc22EraseLiveTernFailed

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Deck (Suit)

/-- Two ordered triples and two suits prescribing a support chart. -/
structure Chart where
  /-- Triple of paired keys in a row chart. -/
  p : Three
  /-- Triple of absent keys in a row chart. -/
  r : Three
  /-- Suit specifying the odd layer in a row chart. -/
  i : Suit
  /-- Suit specifying the complementary even layer in a row chart. -/
  h : Suit

/-- One of nine exceptional charts with explicit triples and suits. -/
@[expose] def stop (j : Fin 9) : Chart :=
  let short : Suit := if j.val < 6 then ⟨2,5,6,9⟩ else ⟨3,4,6,9⟩
  let holes : Suit := if j.val < 6 then ⟨3,4,7,8⟩ else ⟨0,5,7,10⟩
  match j.val with
  | 0 | 6 => ⟨⟨0,7,5⟩,⟨3,4,9⟩,short,holes⟩
  | 1 => ⟨⟨3,4,5⟩,⟨0,7,9⟩,short,holes⟩
  | 2 | 7 => ⟨⟨2,4,9⟩,⟨0,3,6⟩,short,holes⟩
  | 3 => ⟨⟨0,6,9⟩,⟨2,3,4⟩,short,holes⟩
  | 4 => ⟨⟨4,8,7⟩,⟨3,6,9⟩,short,holes⟩
  | _ => ⟨⟨3,9,7⟩,⟨4,6,8⟩,short,holes⟩

/-- Failure condition specialized to a tabulated exceptional chart. -/
abbrev stopped (j : Fin 9) :=
  Failure (stop j).p (stop j).r (stop j).i (stop j).h

theorem stopped_0 : stopped 0 := by decide
theorem stopped_1 : stopped 1 := by decide
theorem stopped_2 : stopped 2 := by decide
theorem stopped_3 : stopped 3 := by decide
theorem stopped_4 : stopped 4 := by decide
theorem stopped_5 : stopped 5 := by decide
theorem stopped_6 : stopped 6 := by decide
theorem stopped_7 : stopped 7 := by decide
theorem stopped_8 : stopped 8 := by decide

theorem signed_stops (j : Fin 9) : stopped j := by
  have cases9 : ∀ x : Fin 9, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 := by
    decide
  rcases cases9 j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stopped_0
  · exact stopped_1
  · exact stopped_2
  · exact stopped_3
  · exact stopped_4
  · exact stopped_5
  · exact stopped_6
  · exact stopped_7
  · exact stopped_8

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
