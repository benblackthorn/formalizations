module

public import RFT31SignedActionStatement
public import RFT31LiteralLabels

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60

/-- Block index of each of the 29 starting pairs. -/
abbrev part (j : Fin 29) : Fin 12 :=
  match j.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 1
  | 5 => 4
  | 6 => 5
  | 7 => 4
  | 8 => 5
  | 9 => 6
  | 10 => 7
  | 11 => 6
  | 12 => 2
  | 13 => 3
  | 14 => 1
  | 15 => 2
  | 16 => 0
  | 17 => 8
  | 18 => 9
  | 19 => 9
  | 20 => 8
  | 21 => 10
  | 22 => 11
  | 23 => 10
  | 24 => 11
  | 25 => 7
  | 26 => 10
  | 27 => 9
  | 28 => 11
  | _ => 0

/-- One signed turn per arrow. The reversal and shift arguments are
indexed by the output shore, not by the input shore after a swap. -/
abbrev nominated (j : Fin 29) : Move60 :=
  match j.val with
  | 16 => ⟨8,false,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,false,
    (fun b => if b then true else false),(fun b => if b then 13 else 3)⟩⟩
  | 4 => ⟨8,true,⟨⟨11,19,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,true,
    (fun b => if b then false else true),(fun b => if b then 17 else 12)⟩⟩
  | 14 => ⟨4,false,⟨⟨11,19,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,true,
    (fun b => if b then true else false),(fun b => if b then 2 else 1)⟩⟩
  | 12 => ⟨8,true,⟨⟨11,19,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,true,
    (fun b => if b then true else true),(fun b => if b then 15 else 21)⟩⟩
  | 15 => ⟨4,true,⟨⟨9,3,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,false,
    (fun b => if b then true else true),(fun b => if b then 5 else 16)⟩⟩
  | 13 => ⟨8,false,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,false,
    (fun b => if b then false else false),(fun b => if b then 4 else 10)⟩⟩
  | 7 => ⟨8,false,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,false,
    (fun b => if b then false else true),(fun b => if b then 14 else 1)⟩⟩
  | 8 => ⟨8,false,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,true,
    (fun b => if b then true else false),(fun b => if b then 17 else 2)⟩⟩
  | 11 => ⟨8,false,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,true,
    (fun b => if b then false else false),(fun b => if b then 10 else 4)⟩⟩
  | 25 => ⟨8,true,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,false,
    (fun b => if b then false else true),(fun b => if b then 16 else 0)⟩⟩
  | 20 => ⟨8,false,⟨⟨5,21,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,false,
    (fun b => if b then true else true),(fun b => if b then 17 else 13)⟩⟩
  | 19 => ⟨4,false,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,true,
    (fun b => if b then true else false),(fun b => if b then 19 else 6)⟩⟩
  | 27 => ⟨8,false,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,true,
    (fun b => if b then false else true),(fun b => if b then 20 else 19)⟩⟩
  | 23 => ⟨4,false,⟨⟨5,21,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,false,
    (fun b => if b then true else false),(fun b => if b then 23 else 0)⟩⟩
  | 26 => ⟨8,true,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,false,
    (fun b => if b then false else true),(fun b => if b then 19 else 0)⟩⟩
  | 24 => ⟨4,false,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,true,
    (fun b => if b then true else false),(fun b => if b then 19 else 6)⟩⟩
  | 28 => ⟨8,true,⟨⟨1,1,of_decide_eq_true rfl,of_decide_eq_true rfl⟩,false,
    (fun b => if b then true else true),(fun b => if b then 12 else 0)⟩⟩
  | _ => ⟨0,false,plainFrame⟩

/-- The nominated move carries the block leader to this start in the digit test. -/
@[expose] def accepted (j : Fin 29) : Prop :=
  accept (indexedStart (leader (part j))) (indexedStart j) (nominated j) = true

/-- Congruence modulo sixty of one starting digit and its transformed leader digit. -/
abbrev cell (j : Fin 29) (b : Bool) (v : Time) : Prop :=
  (60 : ℤ) ∣ baseDigit (indexedStart j) b v -
    movedDigit (indexedStart (leader (part j))) (nominated j) b v

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
