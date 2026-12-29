module

public import Cyc22EraseLiveThreeOrder

public section

/- Preserve the normalized P,Q positions at v>0. At v=0 use two actual
   singleton-row keys instead, never a surrogate orbit representative. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary

/-- Identity affine step on the residue grid. -/
@[expose] def same : Gate.Step := (1,0)

theorem unchanged (X : Finset G) : LiveTwo.pullMask same X = X := by
  ext j
  rw [LiveTwo.at_pull]
  change (1:G)*j+0 ∈ X ↔ j ∈ X
  rw [one_mul,add_zero]

/-- Presence of zero and one among odd-only keys when no rows are doubled. -/
@[expose] def Extreme (R : Finset G) : Prop :=
  (doubled R).card = 0 → 0 ∈ alone R ∧ 1 ∈ alone R

theorem singleton {R : Finset G} {j : Axis} (z : (doubled R).card = 0)
    (k : j ∈ short R) : j ∈ alone R := by
  have h := (Finset.mem_filter.mp k).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,h⟩
  intro a
  have bad : j ∈ doubled R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,h⟩
  rw [Finset.card_eq_zero.mp z] at bad
  simp at bad

theorem rows {R C : Finset G} (seats : Seats R C) :
    ∃ a : Gate.Step, (short (LiveTwo.pullMask a R)).card = (short R).card ∧
      (doubled (LiveTwo.pullMask a R)).card = (doubled R).card ∧
      ((doubled (LiveTwo.pullMask a R)).card = 1 →
        doubled (LiveTwo.pullMask a R) = {0} ∧ missed (LiveTwo.pullMask a R) = {1}) ∧
      ((doubled (LiveTwo.pullMask a R)).card = 2 → doubled (LiveTwo.pullMask a R) = {0,1}) ∧
      Extreme (LiveTwo.pullMask a R) := by
  by_cases z : (doubled R).card = 0
  · have d := seats.wide
    have low : 2 ≤ (short R).card := by
      rcases d with e|e <;> rw [e] <;> decide
    obtain ⟨u,v,h,g,ne⟩ := pick (short R) low
    obtain ⟨a,p,e,f,act⟩ := LiveTwo.lift_slots true u v ne
    obtain ⟨sz,pr⟩ := keep act R
    refine ⟨a,sz,pr,fun n => ((by decide : (0:ℕ) ≠ 1) ((pr.trans z).symm.trans n)).elim,
      fun n => ((by decide : (0:ℕ) ≠ 2) ((pr.trans z).symm.trans n)).elim,fun n => ⟨?_,?_⟩⟩
    · apply singleton n
      rw [short_pull act,e]
      exact h
    · apply singleton n
      rw [short_pull act,f]
      exact g
  refine ⟨same,?_⟩
  rw [unchanged]
  exact ⟨rfl,rfl,seats.pivot,seats.dyad,fun n => (z n).elim⟩

/-- Normalized seats with the extreme condition and a column key at two or three. -/
@[expose] def Ready (R C : Finset G) : Prop :=
  Seats R C ∧ Extreme R ∧ (2 ∈ short C ∨ 3 ∈ short C)

theorem last_key {R C : Finset G} {y : Axis} (ready : Ready R C)
    (it : short C = Triple.triple (I y)) : y = 2 ∨ y = 3 := by
  have e := ready.2.2
  rw [it] at e
  have k : ∀ j : Axis, (2 ∈ Triple.triple (I j) ∨ 3 ∈ Triple.triple (I j)) →
      j = 2 ∨ j = 3 := by decide
  exact k y e

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
