module

public import Cyc22EraseLiveTernMeet
public import Cyc22EraseLiveNoOne

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (layer width smallBit)
open LiveTwo (rowKeys)

variable {q : ℂ} {X Y : Finset G}

theorem unequal (p : LiveTwo.PivotRows Y) : ¬ Agree Y := by
  have a : 0 ∉ rowKeys Y := fun t => (Finset.mem_erase.mp t).1 rfl
  have b : 1 ∉ rowKeys Y := fun t =>
    ((LiveTwo.crossed p 1).2.mpr rfl).2 (Finset.mem_erase.mp t).2
  obtain ⟨west,east⟩ := pivot_bits p
  intro equal
  unfold Agree keySum at equal
  rw [west,east,Finset.sum_insert a,Finset.sum_insert b] at equal
  exact (by decide : (0 : Key) ≠ 1) (add_right_cancel equal)

theorem no_thirteen (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (wide : width X = 5) (short : width Y = 4)
    (triple : (Split.paired X).card = 3) : (Split.paired Y).card ≠ 1 := by
  intro one
  obtain ⟨a,f,_,_,L⟩ := LiveTwo.lift_slots (smallBit X) 0 1 (by decide)
  obtain ⟨b,size,p⟩ := LiveTwo.pivot src.2.1 one
  obtain ⟨hr,hit⟩ := LiveTwo.preimage hq src a b
  have kept := LiveTwo.key_card f _ _ (LiveTwo.pair_pull L X)
  exact unequal p (meeting hr hit ((LiveTwo.short_card X L).trans wide) (size.trans short)
    (kept.trans triple))

/-- Six remaining paired-count configurations with second count two or three. -/
@[expose] def Six (u v : ℕ) : Prop :=
  (v = 2 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨ (v = 3 ∧ (u = 0 ∨ u = 2 ∨ u = 4))

theorem after_thirteen (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) :
    Live q X Y ∧ width X = 5 ∧
    (X,Y) ∈ motionCell q (4,5,(Split.paired Y).card,(Split.paired X).card) ∧
    Six (Split.paired Y).card (Split.paired X).card := by
  obtain ⟨src,wide,mem,rest⟩ := after_one hq n short
  refine ⟨src,wide,mem,?_⟩
  rcases rest with left|⟨triple,branch⟩
  · exact Or.inl left
  have no := no_thirteen hq src wide short triple
  refine Or.inr ⟨triple,?_⟩
  rcases branch with u|u|u|u
  · exact Or.inl u
  · exact (no u).elim
  · exact Or.inr (Or.inl u)
  exact Or.inr (Or.inr u)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
