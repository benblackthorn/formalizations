module

public import ConductorDescent.Applications.PentagonBits

/-!
# Simultaneous tests on short fields

Intersect a consecutive family of tests or unite a sparse
family. Equality of short words is tested one place at a time.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


/-- Intersection of the first n tests. -/
@[expose]
def requireAll (f : Bits) : ℕ → ℕ
  | 0 => space
  | j+1 => requireAll f j &&& f j

/-- Union over a supplied list of indices. -/
@[expose]
def collect (f : Bits) : List ℕ → ℕ
  | [] => 0
  | j :: js => f j ||| collect f js

/-- Equality on the first n places. -/
@[expose]
def agrees (x y : Bits) (n : ℕ) :=
  requireAll (fun j => flip (x j ^^^ y j)) n

variable {i : ℕ}

theorem require_bit (hi : i < width) (f : Bits) (n : ℕ) :
    (requireAll f n).testBit i = true ↔ ∀ j < n, (f j).testBit i = true := by
  induction n with
  | zero => simp [requireAll, space_bit hi]
  | succ n ih =>
    rw [requireAll, Nat.testBit_and, Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

theorem collect_bit (f : Bits) (js : List ℕ) (i : ℕ) :
    (collect f js).testBit i = true ↔ ∃ j ∈ js, (f j).testBit i = true := by
  induction js with
  | nil => simp [collect]
  | cons j js ih => simp [collect, ih]

theorem agrees_bit (hi : i < width) (x y : Bits) (n : ℕ) :
    (agrees x y n).testBit i = true ↔ value x n i = value y n i := by
  rw [agrees, require_bit hi]
  have he (j : ℕ) :
      (flip (x j ^^^ y j)).testBit i = true ↔ (x j).testBit i = (y j).testBit i := by
    rw [flip_bit hi, Nat.testBit_xor]
    cases (x j).testBit i <;> cases (y j).testBit i <;> decide
  simp only [he]
  constructor
  · exact fun h => rank_congr h
  intro h j hj
  rw [← read_bit x i hj, ← read_bit y i hj, h]

theorem le_bit (hi : i < width) (x y : Bits) (n : ℕ) :
    (flip (gt x y n)).testBit i = true ↔ value x n i ≤ value y n i := by
  rw [flip_bit hi, Bool.not_eq_true', ← Bool.not_eq_true, polarity hi, Nat.not_lt]

end ConductorDescent.Pentagon.Binary
