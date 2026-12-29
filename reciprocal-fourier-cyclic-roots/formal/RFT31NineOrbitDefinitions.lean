module

public import Mathlib.Data.ZMod.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

/-- Time indices modulo 26. -/
abbrev Time := ZMod 26
/-- Phase exponents modulo nine. -/
abbrev Phase := ZMod 9
/-- Word of 26 phase exponents. -/
abbrev Word := Time → Phase
/-- Two phase words indexed by a Boolean. -/
abbrev Pair := Bool → Word
/-- Indices of the 49 roster representatives. -/
abbrev Index := Fin 49

/-- False is the first shore. A reversal changes both signs. -/
structure Move where
  /-- Time multiplier of a roster move. -/
  time : Time
  /-- Phase multiplier of a roster move. -/
  phase : Phase
  /-- Whether the move exchanges the two words. -/
  swap : Bool
  /-- Reversal flags for the two output words. -/
  reverse : Bool → Bool
  /-- Independent time shifts of the two words. -/
  shift : Bool → Time

/-- Flip a Boolean when the controlling bit is true. -/
abbrev toggle (e b : Bool) := if e then !b else b

/-- Negate the input when the orientation bit is true. -/
abbrev orient {A : Type*} [Neg A] (e : Bool) (x : A) : A := if e then -x else x

/-- Time and phase multipliers are units in their respective rings. -/
abbrev Valid (g : Move) : Prop := IsUnit g.time ∧ IsUnit g.phase

/-- Apply the signed time and phase multipliers, shifts and optional swap. -/
abbrev act (g : Move) (x : Pair) : Pair :=
  fun b j => orient (g.reverse b) g.phase *
    x (toggle g.swap b) (orient (g.reverse b) g.time * j + g.shift b)

/-- One pair is the image of the other under a valid move. -/
abbrev Same (x y : Pair) : Prop := ∃ g : Move, Valid g ∧ act g x = y

/-- Sample the time unit and sign first, and rotate the sampled word. -/
abbrev rotated (g : Move) (x : Pair) : Pair :=
  fun b j => orient (g.reverse b) g.phase *
    x (toggle g.swap b) (orient (g.reverse b) g.time * (j + g.shift b))

/-- Equivalence using the reader convention for rotated pairs. -/
abbrev ReaderSame (x y : Pair) : Prop := ∃ g : Move, Valid g ∧ rotated g x = y

/-- Some letter of the word is a unit modulo nine. -/
abbrev Primitive (w : Word) : Prop := ∃ j, IsUnit (w j)

/-- Exactly the finite list in the ninth-root computation. -/
inductive Input where
  | ternary : Fin 32 → Input
  | circle : Fin 29 → Fin 6 → Input
  | rigid : Input

/-- A word is written right-to-left in hexadecimal: label zero is the low nibble. -/
abbrev unpack (n : ℕ) : Word := fun j => ((n / 16 ^ j.val % 16 : ℕ) : Phase)

/-- Unpack two integers into the first and second words. -/
abbrev readPair (a b : ℕ) : Pair := fun second => unpack (if second then b else a)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
