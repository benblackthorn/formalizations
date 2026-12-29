module

public import BHP9FreshUnit
public import BHT1LiteralGroup
public import BHT1LetterRanks

public section

/- Generated words and the orientation of both inverse factors. -/
namespace BHP9.Fresh.Scan
open Butson.TensorScale.Literal
open Butson.TensorScale.Literal.Bridge (letters)
open scoped Matrix

/-- The four unit exponents acting on twelfth roots of unity. -/
abbrev Unit12 := (ZMod 12)ˣ

/-- Berezin matrix of the seed after the selected unit twist. -/
@[expose] noncomputable def basic (u : Unit12) : Mat := letters 12 H u

/-- Product of normalized Berezin matrices in the specified order. -/
@[expose] noncomputable def original (xs : List Unit12) : Mat :=
  xs.foldr (fun u X => basic u * X) 1

/-- Apply a matrix on the left and its adjoint on the right. -/
@[expose] noncomputable def push (X Y : Mat) : Mat := X * Y * Xᴴ

/-- Skew-Hermitian part of a fourth power without the factor of one half. -/
@[expose] noncomputable def active (X : Mat) : Mat := X^4 - (X^4)ᴴ

theorem lift_basic (u : Unit12) :
    action H primitive powers balanced (liftLetter H primitive powers balanced u) = basic u :=
  congrArg (fun g : Ambient Site => g.val)
    (liftLetter_for_readback H primitive powers balanced u)

theorem original_left (xs : List Unit12) : LeftUnit (original xs) := by
  induction xs with
  | nil =>
    change (1 : Mat)ᴴ * 1 = 1
    simp
  | cons u xs ih => exact left_product (letter_left u) ih

end BHP9.Fresh.Scan
