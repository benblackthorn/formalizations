module

public import RFT31Mod60Statement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs

/-- Phase digit and signed height at one position of a length-26 word. The Boolean value false
selects the first shore. Only index 5 reaches the final two branches. -/
@[expose] def cell (i : Fin 6) (b : Bool) (j : Fin 26) : ℤ × ℤ :=
  match i.val, b with
  | 0, false =>
      (([11,11,11,0,3,4,3,7,8,4,7,11,3,7,7,7,0,3,8,3,11,4,8,11,7,3] : List ℤ).get j,
       ([1,1,1,0,1,0,1,1,0,0,1,1,1,1,1,1,0,1,0,1,1,0,0,1,1,1] : List ℤ).get j)
  | 0, true =>
      (([0,11,11,11,3,7,11,8,4,11,3,8,3,0,7,7,7,3,11,7,4,8,7,3,4,3] : List ℤ).get j,
       ([0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1,0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1] : List ℤ).get j)
  | 1, false =>
      (([0,0,3,9,4,8,3,9,11,1,4,8,4,8,7,5,7,5,3,9,11,1,7,5,11,1] : List ℤ).get j,
       ([0,0,-1,-1,0,0,-1,-1,-1,-1,0,0,0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1] : List ℤ).get j)
  | 1, true =>
      (([3,9,0,0,7,5,11,1,7,5,3,9,11,1,11,1,8,4,8,4,7,5,3,9,8,4] : List ℤ).get j,
       ([1,1,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,1,1,1,1,0,0] : List ℤ).get j)
  | 2, false =>
      (([0,0,11,1,3,9,11,1,8,4,3,9,3,9,7,5,7,5,11,1,8,4,7,5,8,4] : List ℤ).get j,
       ([0,0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,0] : List ℤ).get j)
  | 2, true =>
      (([11,1,11,1,3,9,3,9,4,8,7,5,3,9,7,5,0,0,4,8,11,1,4,8,7,5] : List ℤ).get j,
       ([1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,1,0,0,0,0,1,1,0,0,1,1] : List ℤ).get j)
  | 3, false =>
      (([0,11,11,11,3,7,11,4,8,11,3,4,3,0,7,7,7,3,11,7,8,4,7,3,8,3] : List ℤ).get j,
       ([0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1,0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1] : List ℤ).get j)
  | 3, true =>
      (([11,11,11,0,3,8,3,7,4,8,7,11,3,7,7,7,0,3,4,3,11,8,4,11,7,3] : List ℤ).get j,
       ([1,1,1,0,1,0,1,1,0,0,1,1,1,1,1,1,0,1,0,1,1,0,0,1,1,1] : List ℤ).get j)
  | 4, false =>
      (([0,3,4,3,1,8,4,7,5,3,1,7,1,0,9,8,9,11,4,8,5,7,9,11,5,11] : List ℤ).get j,
       ([0,-1,0,-1,-1,0,0,-1,-1,-1,-1,-1,-1,0,-1,0,-1,-1,0,0,-1,-1,-1,-1,-1,-1] : List ℤ).get j)
  | 4, true =>
      (([0,9,4,9,7,8,4,1,11,9,7,1,7,0,3,8,3,5,4,8,11,1,3,5,11,5] : List ℤ).get j,
       ([0,-1,0,-1,-1,0,0,-1,-1,-1,-1,-1,-1,0,-1,0,-1,-1,0,0,-1,-1,-1,-1,-1,-1] : List ℤ).get j)
  | _, false =>
      (([0,11,5,11,9,7,5,4,8,11,9,4,9,0,1,7,1,3,5,7,8,4,1,3,8,3] : List ℤ).get j,
       ([0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1,0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1] : List ℤ).get j)
  | _, true =>
      (([11,1,3,5,11,5,0,9,8,9,7,4,8,1,11,9,7,1,7,0,3,4,3,5,8,4] : List ℤ).get j,
       ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1,1,1,1,1,0,1,0,1,1,0,0] : List ℤ).get j)

/-- The six further signed presentations. For a primitive twelfth root q
use physical parameter z = q t and coefficient root q². No dephasing or
base subtraction is applied to either height row. -/
@[expose] def X (i : Fin 6) : Mod60.Digits where
  color b j :=
    let p := cell i b ⟨j.val, ZMod.val_lt j⟩
    ((p.1 + p.2) % 12).toNat / 2
  height b j := (cell i b ⟨j.val, ZMod.val_lt j⟩).2
  base b :=
    match i.val, b with
    | 0, false => 0
    | 0, true => -1
    | 4, true => -1
    | _, false => -1
    | _, true => 0

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SixInputs
