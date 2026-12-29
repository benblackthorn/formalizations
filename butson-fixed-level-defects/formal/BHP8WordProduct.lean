module

public import BHP8ClockFields


public section

/- A word is evaluated in order: the head is the leftmost matrix.
   Only the tensor functor and the two matrix axes are separated. -/
noncomputable section

namespace Butson.EightMoment
open Butson.SheetMeasure.Moments (tensor)

variable {q : ℕ} [NeZero q]
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Ordered product of the twist matrices in a word, with empty product the identity. -/
@[expose] def productOf (A : (ZMod q)ˣ → Matrix I I ℂ) : List (ZMod q)ˣ → Matrix I I ℂ
  | [] => 1
  | u :: us => A u * productOf A us

end Butson.EightMoment
