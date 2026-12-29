module

import RFT31OriginalSixCandidate
public import RFT31CanonicalIntake
import RFT31ThreeCountsSeparate
import RFT31SignedActionArrows
import RFT31EighteenDescent
import RFT31Mod60Compare
import RFT31Mod60Lists

public section

open RFT31.OriginalSix.Pilot.FaceBridge renaming indexed_narrow → shortIndex

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.ByLeaders

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint
open Action

variable {X : Six} {B : Inventory} {ζ : ℂ}

theorem blocks_iff (hx : bounded X) :
    exclusions X ↔ ∀ k l, direct (chosen X k) (chosen X l) → k = l := by
  constructor
  · intro h k l hd
    cases k with
    | inl i =>
      cases l with
      | inl j => exact congrArg Sum.inl ((ThreeCounts.separate i j).mp hd)
      | inr j => exact (h.1 i j hd).elim
    | inr i =>
      cases l with
      | inl j =>
        exact (h.1 j i (digitSymm (hx i) (shortIndex (leader j)) hd)).elim
      | inr j =>
        rcases lt_trichotomy i j with hij | hij | hij
        · exact (h.2 i j hij hd).elim
        · exact congrArg Sum.inr hij
        · exact (h.2 j i hij (digitSymm (hx i) (hx j) hd)).elim
  · intro h
    constructor
    · intro k j hd
      have he := h (.inl k) (.inr j) hd
      cases he
    · intro i j hij hd
      exact (ne_of_lt hij) (Sum.inr.inj (h (.inr i) (.inr j) hd))

theorem viaLeaders (hx : bounded B.extra) (i j : Origin) :
    direct (input B i) (input B j) ↔
      direct (chosen B.extra (block i)) (chosen B.extra (block j)) := by
  have hi := sourceBound (B := B) hx i
  have hj := sourceBound (B := B) hx j
  have hbi := chosenBound hx (block i)
  have hbj := chosenBound hx (block j)
  constructor
  · intro h
    exact digitTrans hbi hj hbj
      (digitTrans hbi hi hj (fromBlock (B := B) hx i) h) (toBlock (B := B) hx j)
  · intro h
    exact digitTrans hi hbj hj
      (digitTrans hi hbi hbj (toBlock (B := B) hx i) h) (fromBlock (B := B) hx j)

theorem direct_iff_block (hx : bounded B.extra) :
    exclusions B.extra ↔
      ∀ i j, direct (input B i) (input B j) ↔ block i = block j := by
  constructor
  · intro h i j
    rw [viaLeaders (B := B) hx]
    refine ⟨(blocks_iff hx).mp h _ _,?_⟩
    intro he
    rw [he]
    exact digitRefl (chosenBound hx _)
  · intro h
    apply (blocks_iff hx).mpr
    intro i j hd
    have ht := h (pick i) (pick j)
    rw [sourceSlot,sourceSlot,retract,retract] at ht
    exact ht.mp hd

/-- The precise orbit kernel, independent of the choice of a target table.
Every block is attained at its own pick. -/
theorem kernel_iff (hζ : IsPrimitiveRoot ζ 60) (hx : bounded B.extra) :
    let D := asList (display ζ B)
    exclusions B.extra ↔
      ∀ i j, tracked (supplied D i) (supplied D j) ↔ block i = block j := by
  change exclusions B.extra ↔ ∀ i j,
    tracked (supplied (asList (display ζ B)) i) (supplied (asList (display ζ B)) j) ↔
      block i = block j
  rw [direct_iff_block (B := B) hx]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [resource,resource,Mod60.complete hζ (sourceBound (B := B) hx i) (sourceBound (B := B) hx j)]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.ByLeaders
