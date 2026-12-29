module

public import Cyc22SevenZeroSplit
public import Cyc22SevenSixExit

/-!
# Projection to the exact eight-by-nine target, conditional on its written inputs

The proof below projects to the type of AdjFold.Input.eight; it does not
import an instance of AdjFold.Input. None of the seven fields is inferred
from the target count.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton

variable (q : C22ProjectiveRoot)

/-- Keep every remaining written obligation explicit. -/
structure EightNeeds : Prop where
  oneParent : ExtendSix q 1
  twoParent : ExtendSix q 2
  noRepeated : NoSixRepeated q
  noTwo : NoSixTwo q
  oneCount : (balancedOne q).card = 24200
  sevenCount : (zeroSeven q).card = 12100
  threeCount : (zeroSix q).card = 24200

/-- Symbolic identity before any of the three positive counts. -/
theorem eight_split (one : ExtendSix q 1) (two : ExtendSix q 2)
    (rep : NoSixRepeated q) (miss : NoSixTwo q) :
    (positiveSites q 8 9 \ EightField.deleted).card =
      (balancedOne q).card + ((zeroSeven q).card + (zeroSix q).card) := by
  rw [three_card, six_empty q one two rep, Finset.card_empty, Nat.add_zero,
    zero_card q miss]

/-- Exactly the equality of the eight field in the original adjacent input. -/
theorem eight_residual (h : EightNeeds q) :
    (positiveSites q 8 9 \ EightField.deleted).card = 12100 + 2 * 24200 := by
  calc
    _ = (balancedOne q).card + ((zeroSeven q).card + (zeroSix q).card) :=
      eight_split q h.oneParent h.twoParent h.noRepeated h.noTwo
    _ = 24200 + (12100 + 24200) := by rw [h.oneCount, h.sevenCount, h.threeCount]
    _ = _ := by decide

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
