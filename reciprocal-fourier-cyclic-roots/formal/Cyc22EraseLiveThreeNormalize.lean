module

public import Cyc22EraseLiveThreeSeats

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- Lift two ordered slots to genuine physical units before screening the rows.
   A second column at the zero bit is never inferred from a short key alone. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary

/-- Normalized row and column supports with prescribed layer sizes and doubled positions. -/
structure Seats (R C : Finset G) : Prop where
  row : R.card = 11
  col : C.card = 11
  wide : (short R).card = 4 ∨ (short R).card = 5
  narrow : (short C).card = 3
  beginKeys : 0 ∈ short C ∧ 1 ∈ short C
  branch : Branch (doubled C).card (doubled R).card
  pivot : (doubled R).card = 1 → doubled R = {0} ∧ missed R = {1}
  dyad : (doubled R).card = 2 → doubled R = {0,1}

theorem pull_pair {S : Finset G} {a : Gate.Step} {p : LiveTwo.K11 ≃ LiveTwo.K11}
    (act : LiveTwo.SplitAction (Split.smallBit S) a p) :
    (doubled (LiveTwo.pullMask a S)).card = (Split.paired S).card := by
  rw [both_tag]
  exact LiveTwo.key_card p _ _ (LiveTwo.pair_pull act S)

theorem columns (V : Finset G) (small : Split.width V = 3) :
    ∃ b : Gate.Step, (short (LiveTwo.pullMask b V)).card = 3 ∧
      (0 : Axis) ∈ short (LiveTwo.pullMask b V) ∧ 1 ∈ short (LiveTwo.pullMask b V) ∧
      (doubled (LiveTwo.pullMask b V)).card = (Split.paired V).card := by
  obtain ⟨x,y,hx,hy,ne⟩ := pick (Split.layer V (Split.smallBit V))
    (show 2 ≤ Split.width V by rw [small]; decide)
  obtain ⟨b,p,e,f,act⟩ := LiveTwo.lift_slots (Split.smallBit V) x y ne
  refine ⟨b,?_,?_,?_,pull_pair act⟩
  · erw [short_tag,LiveTwo.short_card V act,small]
  · erw [short_tag,LiveTwo.layer_pull act V true,e]
    exact hx
  · erw [short_tag,LiveTwo.layer_pull act V true,f]
    exact hy

theorem rows (A : Finset G) (c : A.card = 11) :
    ∃ a : Gate.Step, (short (LiveTwo.pullMask a A)).card = Split.width A ∧
      (doubled (LiveTwo.pullMask a A)).card = (Split.paired A).card ∧
      ((Split.paired A).card = 1 → doubled (LiveTwo.pullMask a A) = {0} ∧
        missed (LiveTwo.pullMask a A) = {1}) ∧
      ((Split.paired A).card = 2 → doubled (LiveTwo.pullMask a A) = {0,1}) := by
  by_cases z : (Split.paired A).card = 0
  · obtain ⟨a,e,h,g⟩ := LiveTwo.no_repeats c z
    refine ⟨a,?_,?_,fun b => ((by decide : (0:ℕ) ≠ 1) (z.symm.trans b)).elim,
      fun b => ((by decide : (0:ℕ) ≠ 2) (z.symm.trans b)).elim⟩
    · erw [short_tag,e]
    · erw [both_tag,h,z,Finset.card_empty]
  by_cases o : (Split.paired A).card = 1
  · obtain ⟨a,e,h,g⟩ := LiveTwo.pivot c o
    refine ⟨a,?_,?_,fun _ => ?_,fun b => ((by decide : (1:ℕ) ≠ 2) (o.symm.trans b)).elim⟩
    · erw [short_tag,e]
    · erw [both_tag,h,o,Finset.card_singleton]
    · erw [both_tag,gap_tag]
      exact ⟨h,g⟩
  obtain ⟨x,y,hx,hy,ne⟩ := pick (Split.paired A) (lt_of_le_of_ne (Nat.pos_of_ne_zero z) (Ne.symm o))
  obtain ⟨a,p,e,f,act⟩ := LiveTwo.lift_slots (Split.smallBit A) x y ne
  refine ⟨a,?_,pull_pair act,fun b => (o b).elim,?_⟩
  · erw [short_tag,LiveTwo.short_card A act]
  intro t
  have h₀ : (0 : Axis) ∈ doubled (LiveTwo.pullMask a A) := by
    erw [both_tag,LiveTwo.pair_pull act A,e]
    exact hx
  have h₁ : (1 : Axis) ∈ doubled (LiveTwo.pullMask a A) := by
    erw [both_tag,LiveTwo.pair_pull act A,f]
    exact hy
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    rcases Finset.mem_insert.mp hj with eq|eq
    · exact eq.symm ▸ h₀
    · exact (Finset.mem_singleton.mp eq).symm ▸ h₁
  · rw [pull_pair act,t]
    decide

theorem overlap_card (C : Finset G) :
    (doubled C).card + (short C ∩ holes C).card = (short C).card := by
  have e : short C ∩ holes C = alone C := by
    ext x
    simp [short,holes,alone,and_comm]
  rw [e,alone_size]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
end
