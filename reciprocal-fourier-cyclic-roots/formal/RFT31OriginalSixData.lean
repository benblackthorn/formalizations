module

public import RFT31FurtherDigits
public import RFT31LiteralLabels

public section

namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

/-- Candidate labels only: first the twelve leaders, then the six new inputs. -/
@[expose] def number18 : Blocks → Target
  | .inl k => ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right 12 6)⟩
  | .inr i => ⟨12 + i.val, Nat.add_lt_add_left i.isLt 12⟩

/-- Block address obtained by splitting the first twelve indices from the last six. -/
@[expose] def address18 (j : Target) : Blocks :=
  if h : j.val < 12 then .inl ⟨j.val, h⟩
  else .inr ⟨j.val - 12, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩

/-- Digit data selected from the twelve leaders or the six additional inputs. -/
@[expose] def selected18 : Blocks → Mod60.Digits
  | .inl k => Mod60.indexedStart (Action.leader k)
  | .inr i => SixInputs.X i

/-- Not a designation of the historical targets. -/
@[expose] def candidate18 : Mod60.Inventory where
  extra := SixInputs.X
  target j := selected18 (address18 j)
  opposite := number18 (.inl 0)

end RFT31.OriginalSix.Pilot.FaceBridge
