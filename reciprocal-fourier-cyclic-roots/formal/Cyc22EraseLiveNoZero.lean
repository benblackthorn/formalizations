module

public import Cyc22EraseLiveMomentFour
public import Cyc22EraseLiveFourLabels
public import Cyc22EraseFlatHalf

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical
open Split (layer width smallBit)

variable {q : ℂ} {X Y : Finset G}

theorem centred_empty (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (row : (layer X true).card = 5) (col : (layer Y true).card = 4)
    (empty : LiveTwo.EmptyRows X) (mean : keySum (layer X true) = 0) : False := by
  have test := physical_moment hq src row col
  unfold RowMoment at test
  rw [LiveTwo.Flat.shadow empty, mean, add_zero, show (0 : Key)^2 = 0 by decide,
    add_zero, ← two_mul] at test
  have sq := cancel 2 _ (by decide) test
  have shape := LiveTwo.Flat.halves (M := layer X true) (by erw [row]; decide) row.le mean sq
  have long : layer X false = (layer X true)ᶜ := by
    have e := LiveTwo.Flat.shadow empty
    rw [bit_compl] at e
    rw [← e,compl_compl]
  exact half_keys hq src false long shape

theorem no_flat (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (row : (layer X true).card = 5) (col : (layer Y true).card = 4)
    (empty : LiveTwo.EmptyRows X) : False := by
  have wide : LiveTwo.Wide X := ⟨by erw [row]; decide,row.le⟩
  obtain ⟨c,src',_,empty',mean⟩ := LiveTwo.Flat.centre hq src wide empty
  have keep : (layer (LiveTwo.pullMask (LiveTwo.Flat.shift c) X) true).card =
      (layer X true).card :=
    LiveTwo.key_card (LiveTwo.Flat.addKey c) _ _
      (LiveTwo.layer_pull (LiveTwo.Flat.physical c) X true)
  exact centred_empty hq src' (keep.trans row) col empty' mean

theorem not_zero (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (wide : width X = 5) (short : width Y = 4) : (Split.paired X).card ≠ 0 := by
  intro zero
  obtain ⟨a,row,empty⟩ := LiveTwo.no_repeats src.1 zero
  obtain ⟨b,p,_,_,L⟩ := LiveTwo.lift_slots (smallBit Y) 0 1 (by decide)
  obtain ⟨hr,src'⟩ := LiveTwo.preimage hq src a b
  exact no_flat hr src' (row.trans wide) ((LiveTwo.short_card Y L).trans short) empty

/-- Paired-count alternatives after the initial fourth-wall cases. -/
@[expose] def Next (u v : ℕ) : Prop :=
  (v = 1 ∧ (u = 2 ∨ u = 4)) ∨
  (v = 2 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
  (v = 3 ∧ (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4))

theorem after_zero (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) :
    Live q X Y ∧ width X = 5 ∧
    (X,Y) ∈ motionCell q (4,5,(Split.paired Y).card,(Split.paired X).card) ∧
    Next (Split.paired Y).card (Split.paired X).card := by
  obtain ⟨src,wide,mem,remaining⟩ := labels hq n short
  refine ⟨src,wide,mem,?_⟩
  rcases remaining with ⟨zero,_⟩ | tail
  · exact (not_zero hq src wide short zero).elim
  exact tail

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
