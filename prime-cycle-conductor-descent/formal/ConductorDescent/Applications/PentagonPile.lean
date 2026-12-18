module

public import ConductorDescent.Applications.PentagonBits

/-!
# Carrying a column of summands

Combine a pair of incoming columns and the sum bit of the
remaining columns. The carry goes straight into the next
place. This lets a weighted sum skip all zero coefficients.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


/-- Number of summands set on one row. -/
@[expose]
def tally (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => digit (x.testBit i) + tally i xs

/-- Return the low column and a list of columns for the next place. -/
@[expose]
def compress : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | [x] => (x, [])
  | x :: y :: xs =>
    let z := compress xs
    (x ^^^ y ^^^ z.1, ((x &&& y) ||| ((x ^^^ y) &&& z.1)) :: z.2)

theorem tally_append (i : ℕ) (xs ys : List ℕ) : tally i (xs ++ ys) = tally i xs + tally i ys := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp only [List.cons_append, tally, ih, Nat.add_assoc]

theorem tally_compress (i : ℕ) (xs : List ℕ) :
    digit ((compress xs).1.testBit i) + 2 * tally i (compress xs).2 = tally i xs := by
  induction xs using compress.induct with
  | case1 => simp [compress, tally, digit]
  | case2 x => simp [compress, tally]
  | case3 x y xs ih =>
    rw [compress]
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, tally]
    cases h₁ : x.testBit i <;> cases h₂ : y.testBit i <;>
      cases h₃ : (compress xs).1.testBit i <;> simp [digit, h₃] at ih ⊢ <;> omega

end ConductorDescent.Pentagon.Binary
