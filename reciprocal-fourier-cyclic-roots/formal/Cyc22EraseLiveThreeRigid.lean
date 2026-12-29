module

public import Cyc22EraseLiveThreeMatch

public section

/- Zero slope: interpolate the quadratic leading coefficient instead of
   treating a free translation as if the column means were equal. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators
open Moment

/-- Explicit sublist of scenes retained by the principal moment test. -/
abbrev Pruned (d : Scene) :=
  d = (2,4,7,8) ∨
  d = (2,5,6,9) ∨
  d = (3,2,7,10) ∨
  d = (3,4,6,7) ∨
  d = (3,5,8,10) ∨
  d = (3,6,9,10)

/-- Pruning condition on increasing disjoint triads with fixed initial key. -/
@[expose] def cutAt (y a : Axis) :=
  ∀ b c : Axis, a.val < b.val → b.val < c.val →
    outside y a → outside y b → outside y c →
    principal (I y) (a,b,c) = 0 → Pruned (y,a,b,c)

theorem cut_at {y a : Axis} (choice : y = 2 ∨ y = 3)
    (j : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8) : cutAt y a := by
  rcases choice with rfl|rfl <;> rcases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold cutAt <;> decide

theorem rigid_column {b : Triad} {r : Dyad} {M : Finset Axis} {y : Axis} {s : Triad}
    (choice : y = 2 ∨ y = 3) (ord : Rise s) (legal : Legal r M y s)
    (size : M.card = 3) (empty : (Triple.triple (I y) ∩ Triple.triple s).card = 0)
    (pass : Pass r M y s) (a : First.flat (stroke P r (I y) s M))
    (sep : Separate b) (mu : M = Triple.triple b) (zero : sl b r = 0) :
    Pruned (y,s) := by
  have off (x : Axis) (m : x ∈ Triple.triple s) : outside y x := by
    have ne : x ∉ Triple.triple (I y) := by
      intro j
      have e : x ∈ Triple.triple (I y) ∩ Triple.triple s := Finset.mem_inter.mpr ⟨j,m⟩
      rw [Finset.card_eq_zero.mp empty] at e
      simp at e
    exact ⟨fun f => ne (by rw [f]; simp [I,Triple.triple]),
      fun f => ne (by rw [f]; simp [I,Triple.triple]),
      fun f => ne (by rw [f]; simp [I,Triple.triple])⟩
  have w : slope P r M = 0 := by
    rw [slope,tri_extract sep mu]
    calc
      _ = sl b r := by unfold sl weighted tri pad; ring
      _ = _ := zero
  have t := interpolate legal.pm legal.qm size pass.1 w
    (offset a (by decide) legal.distinct legal.first legal.last)
  have z := off s.1 (by simp [Triple.triple])
  have bound : ∀ i : Axis, i.val < 11 := by decide
  have k := bound s.2.2
  have u := ord.1
  have v := ord.2
  have emp : ∀ i : Axis, i ≠ 0 → i ≠ 1 → i.val < 9 →
      i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by decide
  exact cut_at choice
    (emp _ z.1 z.2.1 (lt_of_lt_of_le u
      (Nat.le_of_lt_succ (lt_of_lt_of_le v (Nat.le_of_lt_succ k))))) s.2.1 s.2.2 u v z
    (off _ (by simp [Triple.triple])) (off _ (by simp [Triple.triple])) t

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order (yesConfirm)
attribute [local instance] yesConfirm

/-- Simultaneous tests for the central pruned scenes. -/
abbrev centralSeats (p : RailRow) : Prop :=
  suit p (2,4,7,8) ∧
  suit p (2,5,6,9) ∧
  suit p (3,2,7,10) ∧
  suit p (3,4,6,7) ∧
  suit p (3,5,8,10) ∧
  suit p (3,6,9,10)

theorem from_rigid {p : RailRow} {d : Scene} (row : Rigid p)
    (col : Pruned d) : suit p d := by
  have seats : centralSeats p := by
    rcases row with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rcases col with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seats.1
  · exact seats.2.1
  · exact seats.2.2.1
  · exact seats.2.2.2.1
  · exact seats.2.2.2.2.1
  · exact seats.2.2.2.2.2

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
