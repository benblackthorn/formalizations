module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Further.AtFortyFour.Moments.Rules

/-!
# Arithmetic on columns of ternary digits

A pair of bit sets records the coefficients +1 and −1. A common bit
contributes zero. Every identity below holds at an arbitrary index.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

/-- A ternary column encoded by positive and negative bit sets. A bit in both sets contributes
zero. -/
structure Pack where
  /-- Positions contributing one to the column. -/
  pos : ℕ
  /-- Positions contributing minus one to the column. -/
  neg : ℕ

instance : DecidableEq Pack := fun x y => decidable_of_iff
  (x.pos = y.pos ∧ x.neg = y.neg) (by cases x; cases y; simp)

namespace Pack

/-- Regard a bit as zero or one in the ternary field. -/
@[expose]
def bit (v : Bool) : ZMod 3 := if v then 1 else 0

/-- Read the positive bit minus the negative bit at index `i` modulo three. -/
@[expose]
def read (x : Pack) (i : ℕ) : ZMod 3 := bit (x.pos.testBit i) - bit (x.neg.testBit i)

/-- The all-zero column. -/
@[expose]
def empty : Pack := ⟨0,0⟩

/-- The column with a single one at position `i`. -/
@[expose]
def point (i : ℕ) : Pack := ⟨1 <<< i,0⟩

/-- The bits at which the encoded ternary coefficient is nonzero. -/
@[expose]
def occupied (x : Pack) : ℕ := x.pos ^^^ x.neg

/-- Negate the column by exchanging its two bit sets. -/
@[expose]
def flip (x : Pack) : Pack := ⟨x.neg,x.pos⟩

/-- Add two columns coordinate by coordinate modulo three. -/
@[expose]
def add (x y : Pack) : Pack :=
  let a := occupied x
  let b := occupied y
  let both := a &&& b
  let u := omitBits a b
  let v := omitBits b a
  ⟨(u &&& x.pos) ||| (v &&& y.pos) ||| (both &&& x.neg &&& y.neg),
   (u &&& x.neg) ||| (v &&& y.neg) ||| (both &&& x.pos &&& y.pos)⟩

/-- Subtract the second column from the first modulo three. -/
@[expose]
def sub (x y : Pack) : Pack := add x y.flip

/-- Multiply corresponding entries of the two ternary columns. -/
@[expose]
def multiply (x y : Pack) : Pack :=
  let live := occupied x &&& occupied y
  let negative := live &&& (x.pos ^^^ y.pos)
  ⟨live ^^^ negative, negative⟩

/-- Scale the column by a scalar in the ternary field. -/
@[expose]
def scale (a : ZMod 3) (x : Pack) : Pack :=
  if a = 0 then empty else if a = 1 then x else x.flip

theorem read_empty (i : ℕ) : empty.read i = 0 := by simp [empty, read]

theorem read_point (i j : ℕ) : (point i).read j = if i = j then 1 else 0 := by
  simp [point, read, Nat.shiftLeft_eq, Nat.testBit_two_pow, bit, eq_comm]

theorem read_flip (x : Pack) (i : ℕ) : x.flip.read i = -x.read i := by
  simp [read, flip]

theorem read_add (x y : Pack) (i : ℕ) : (add x y).read i = x.read i + y.read i := by
  simp only [add, read, occupied, omitBits, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases x.pos.testBit i <;> cases x.neg.testBit i <;>
    cases y.pos.testBit i <;> cases y.neg.testBit i <;> decide

theorem read_multiply (x y : Pack) (i : ℕ) :
    (multiply x y).read i = x.read i * y.read i := by
  simp only [multiply, read, occupied, Nat.testBit_and, Nat.testBit_xor]
  cases x.pos.testBit i <;> cases x.neg.testBit i <;>
    cases y.pos.testBit i <;> cases y.neg.testBit i <;> decide

theorem read_scale (a : ZMod 3) (x : Pack) (i : ℕ) :
    (scale a x).read i = a * x.read i := by
  have h : ∀ t : ZMod 3, t ≠ 0 → t ≠ 1 → t = -1 := by decide
  unfold scale
  split
  · next e => rw [read_empty, e, zero_mul]
  next l =>
    split
    · next e => rw [e, one_mul]
    next r => rw [read_flip, h a l r, neg_one_mul]

theorem read_zero (x : Pack) (i : ℕ) : x.read i = 0 ↔ x.occupied.testBit i = false := by
  rw [read, occupied, Nat.testBit_xor]
  cases x.pos.testBit i <;> cases x.neg.testBit i <;> decide

end Pack
end Lift

end ConductorDescent.FortyFour
