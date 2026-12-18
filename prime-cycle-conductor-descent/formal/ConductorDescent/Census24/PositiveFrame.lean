module

public import ConductorDescent.Census24.PositiveMask

/-!
# Representing four columns by two choices

Put a singleton first when one exists. The other slots stay in
increasing digit order. This also gives a fixed order on repeated
occurrences of a letter.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- Visit a singleton first, if there is one. -/
@[expose]
def order (x j : ℕ) : List ℕ :=
  let ds := List.range 25
  match ds.find? (fun d => Grid.cell x (j*25+d) == 1) with
  | some d => d :: ds.erase d
  | none => ds

/-- The physical digits of one parity column. -/
@[expose]
def letters (x j : ℕ) : List ℕ :=
  (order x j).flatMap fun d => List.replicate (Grid.cell x (j*25+d)) d

/-- The digit occupying slot `s` of parity `j`. -/
@[expose]
def letter (x j s : ℕ) := (letters x j).getD s 0

/-- Multiplicity of a digit in one selected child. -/
@[expose]
noncomputable def part (x j a : ℕ) (first : Bool) (d : Digit 5) :=
  (List.range 12).countP fun s =>
    letter x j s == d.val && pick a s == first

/-- The two earlier columns are the selected slots, the later two their complements. -/
@[expose]
noncomputable def build (x a b : ℕ) : Frame 5 4 := fun t d =>
  part x (t.val%2) (if t.val%2 == 0 then a else b) (decide (t.val < 2)) d

/-- Independently exchange the two children of either time parity. -/
@[expose]
def change (u v : Bool) (F : Frame 5 4) : Frame 5 4 := fun t =>
  if (if t.val%2 == 0 then u else v) then F (t+2) else F t

theorem four (t : ZMod 4) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  revert t
  decide

end ConductorDescent.Pentagon.Positive
