module

import RFT31OriginalSixCandidate
public import RFT31FaceTable
import RFT31SignedActionArrows

public section

open RFT31.OriginalSix.Pilot.FaceBridge renaming indexed_narrow → shortIndex

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.ByLeaders

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint
open Action

/-- Six additional digit pairs on the time group. -/
abbrev Six := Fin 6 → Digits

/-- This is a convention-dependent choice of representatives, not
a readback of independent historical target words. -/
abbrev chosen (X : Six) : Blocks → Digits
  | .inl k => indexedStart (leader k)
  | .inr j => X j

/-- All six pairs satisfy the height interval constraint. -/
abbrev bounded (X : Six) : Prop := ∀ j, Mod60.narrow (X j)

/-- Exactly 12×6 cross exclusions and the strictly upper triangle
of a six-by-six table. Each negation quantifies over every move. -/
@[expose] def exclusions (X : Six) : Prop :=
  (∀ k j, ¬direct (indexedStart (leader k)) (X j)) ∧
    ∀ i j, i < j → ¬direct (X i) (X j)

variable {X : Six} {B : Inventory}

theorem chosenBound (hx : bounded X) (k : Blocks) : Mod60.narrow (chosen X k) := by
  cases k with
  | inl i => exact shortIndex (leader i)
  | inr j => exact hx j

theorem sourceBound (hx : bounded B.extra) (i : Origin) : Mod60.narrow (input B i) := by
  cases i with
  | inl j => exact shortIndex j
  | inr j => exact hx j

theorem sourceSlot (B : Inventory) (k : Blocks) :
    input B (pick k) = chosen B.extra k := by cases k <;> rfl

theorem fromBlock (hx : bounded B.extra) (i : Origin) :
    direct (chosen B.extra (block i)) (input B i) := by
  cases i with
  | inl j => exact fromLeader j
  | inr j => exact digitRefl (hx j)

theorem toBlock (hx : bounded B.extra) (i : Origin) :
    direct (input B i) (chosen B.extra (block i)) :=
  digitSymm (chosenBound hx _) (sourceBound (B := B) hx i)
    (fromBlock (B := B) hx i)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.ByLeaders
