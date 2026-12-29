module

public import Cyc22EraseLiveThreeTurns

public section

/- In the first six entries the slope is nonzero. The other eleven are
   the rigid addresses. The right disjunct means *both* masks complemented. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators
open Moment

/-- Row and scene identifying one fifth-case test. -/
abbrev Address5 := RailRow × Scene
/-- Explicit list of accepted fifth-case row and scene combinations. -/
abbrev Confirm (k : Address5) : Prop :=
  k = (((7,8,9),2,3),3,4,5,6) ∨
  k = (((3,4,5),9,10),3,4,5,6) ∨
  k = (((5,6,7),9,10),2,3,5,6) ∨
  k = (((5,6,7),2,3),2,3,5,6) ∨
  k = (((5,6,7),9,10),2,7,8,10) ∨
  k = (((5,6,7),2,3),2,7,8,10) ∨
  k = (((3,6,9),5,7),3,5,8,10) ∨
  k = (((2,6,10),3,9),3,6,9,10) ∨
  k = (((3,6,9),5,7),3,2,7,10) ∨
  k = (((2,6,10),3,9),2,5,6,9) ∨
  k = (((2,6,10),3,9),2,4,7,8) ∨
  k = (((2,4,6),7,8),3,6,9,10) ∨
  k = (((6,8,10),4,5),3,6,9,10) ∨
  k = (((2,4,6),7,8),3,5,8,10) ∨
  k = (((6,8,10),4,5),3,5,8,10) ∨
  k = (((4,5,10),8,9),3,4,6,7) ∨
  k = (((2,7,8),3,4),3,4,6,7)

theorem reach5 {k : Address5} (ok : Confirm k) :
    Located (Rkeys k.1.2 (Triple.triple k.1.1)) (Ckeys k.2.1 k.2.2) := by
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (hit 3 1 1 8 9 5 16 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 3 21 21 4 9 5 16 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 3 1 1 17 13 17 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 3 21 21 17 13 17 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 3 1 1 17 9 5 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 3 21 21 17 9 5 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 4 19 7 6 1 1 4 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 4 15 3 17 7 19 5 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 5 19 7 6 17 13 10 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 5 15 3 17 13 17 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 5 15 3 17 9 5 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 6 13 17 4 15 3 12 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 6 9 5 8 15 3 12 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 6 9 5 15 21 21 5 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 6 13 17 19 21 21 5 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 7 17 13 10 3 15 2 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 7 5 9 2 3 15 2 (by decide) (by decide) (by decide) (by decide))

/-- Decision procedure for fifth-case confirmations in the row tests. -/
@[expose, instance_reducible] def yesConfirm (k : Address5) : Decidable (Confirm k) := by
  unfold Confirm
  repeat' first | refine @instDecidableOr _ _ ?_ ?_ | infer_instance
attribute [local instance] yesConfirm

/-- Requirement that a row passing the three cuts has a confirmed address. -/
abbrev suit (p : RailRow) (d : Scene) :=
  Cuts p.1 p.2 (I d.1) d.2 → Confirm (p,d)

/-- Simultaneous confirmation tests over the listed scenes. -/
abbrev seats5 (p : RailRow) : Prop :=
  suit p (2,3,4,7) ∧
  suit p (2,3,5,6) ∧
  suit p (2,6,9,10) ∧
  suit p (2,7,8,10) ∧
  suit p (3,2,4,9) ∧
  suit p (3,2,5,8) ∧
  suit p (3,2,6,7) ∧
  suit p (3,4,5,6) ∧
  suit p (3,7,9,10)

theorem from_loose {p : RailRow} {d : Scene} (row : Loose p)
    (col : Screen d) : suit p d := by
  have seats : seats5 p := by
    rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rcases col with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seats.1
  · exact seats.2.1
  · exact seats.2.2.1
  · exact seats.2.2.2.1
  · exact seats.2.2.2.2.1
  · exact seats.2.2.2.2.2.1
  · exact seats.2.2.2.2.2.2.1
  · exact seats.2.2.2.2.2.2.2.1
  · exact seats.2.2.2.2.2.2.2.2

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
