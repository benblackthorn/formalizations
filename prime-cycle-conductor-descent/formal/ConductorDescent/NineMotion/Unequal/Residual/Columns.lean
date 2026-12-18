module

public import ConductorDescent.NineMotion.Unequal.Records.Survivors

/-!
# Short columns for the capacity tests

Extract the two membership fields once. Every entry of the
shorter list is compared to the original columns. The retained
prefixes fit in the first base-2⁸¹⁹² digit on each page.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

/-- Concatenate the retained prefixes of the membership fields. -/
@[expose]
def compact : List ℕ := eval% (Id.run do
  let ps : List (List Nat × Nat) :=
    [((eval% (((delta% page0).take 58).map fun p => (p.headD 0) &&& (2 ^ 99 - 1))), 99),
      ((eval% (((delta% page1).take 58).map fun p => (p.headD 0) &&& (2 ^ 288 - 1))), 288),
      ((eval% (((delta% page2).take 58).map fun p => (p.headD 0) &&& (2 ^ 206 - 1))), 206),
      ((eval% (((delta% page3).take 58).map fun p => (p.headD 0) &&& (2 ^ 180 - 1))), 180),
      ((eval% (((delta% page4).take 58).map fun p => (p.headD 0) &&& (2 ^ 155 - 1))), 155),
      ((eval% (((delta% page5).take 58).map fun p => (p.headD 0) &&& (2 ^ 405 - 1))), 405),
      ((eval% (((delta% page6).take 58).map fun p => (p.headD 0) &&& (2 ^ 48 - 1))), 48)]
  return (List.range 58).map fun j => ps.foldr (fun p x => p.1.getD j 0 ||| (x <<< p.2)) 0)

/-- Read a membership field from the short list. -/
@[expose]
def shortColumn (a j : ℕ) : ℕ := OddCatalog.small (fun k => compact.getD (a+k) 0) j

private theorem columns : Plane.anyBit (fun j =>
    (shortColumn 29 j ^^^ column pages 29 j) |||
    (shortColumn 0 j ^^^ column pages 0 j)) 29 = 0 := by decide +kernel

theorem short_eq {j : ℕ} (hj : j < 29) :
    shortColumn 29 j = column pages 29 j ∧ shortColumn 0 j = column pages 0 j := by
  have hh (i : ℕ) : ¬ ((shortColumn 29 j ^^^ column pages 29 j) |||
      (shortColumn 0 j ^^^ column pages 0 j)).testBit i = true := by
    intro hx
    have hp : (Plane.anyBit (fun k =>
        (shortColumn 29 k ^^^ column pages 29 k) |||
        (shortColumn 0 k ^^^ column pages 0 k)) 29).testBit i = true :=
      Plane.anyBit_iff.mpr ⟨_, hj, hx⟩
    rw [columns, Nat.zero_testBit] at hp
    exact Bool.false_ne_true hp
  have not_xor (a b : Bool) : ¬(a ^^ b) = true ↔ a = b := by cases a <;> cases b <;> decide
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_xor, not_xor, not_or] at hh
  exact ⟨Nat.eq_of_testBit_eq (fun i => (hh i).1), Nat.eq_of_testBit_eq (fun i => (hh i).2)⟩

end ConductorDescent.NineMotion.Unequal
