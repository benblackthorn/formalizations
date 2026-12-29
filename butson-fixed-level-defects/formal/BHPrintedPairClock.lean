module

public import BHPrintedPairStatements
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

public section

namespace BHPrintedPair.Transfer

private theorem exponent (q n : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / q) = P8.positive q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) / q =
        2 * (Real.pi : ℂ) * Complex.I * n / q + 2 * (Real.pi : ℂ) * Complex.I / q by ring,
      Complex.exp_add, ih, pow_succ]; rfl

theorem character (q : ℕ) [NeZero q] (t : ZMod q) :
    ZMod.stdAddChar t = P8.positive q ^ t.val := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← exponent q t.val]

end BHPrintedPair.Transfer
