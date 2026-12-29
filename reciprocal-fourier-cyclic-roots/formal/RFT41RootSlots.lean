module

public import Mathlib.Data.ZMod.Basic
public import RFT41C14LiteralReadout

public section

/- A new frequency label j reads old label a*j. The inverse unit b
   is used to go back, not to pull the old inverse tuple forward. -/
noncomputable section
namespace RF.T41.RootSlots
open scoped BigOperators

variable {n : ℕ} [NeZero n] {q : ℂ} {a b : ℕ}

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Frequency reading in the general root equations. -/
@[expose] def frequency (z : ℂ) (x : ZMod n → R) (j : ZMod n) : R :=
  ∑ i : ZMod n, algebraMap ℂ R (z^(j.val*i.val)) * x i

/-- Synthesis of the frequency inverses minus the time inverse. -/
@[expose] def tangent (z : ℂ) (y t : ZMod n → R) (i : ZMod n) : R :=
  (∑ j : ZMod n, algebraMap ℂ R (z^(j.val*i.val)) * t j) - y i

end RF.T41.RootSlots
