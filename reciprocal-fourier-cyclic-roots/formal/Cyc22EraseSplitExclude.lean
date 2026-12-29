module

public import Cyc22TinyRepeatCases
public import Cyc22TinyTwoOriginal
public import Cyc22EraseSplitSparseZero
public import Cyc22EraseSplitRankTen

public section

/- Exclude the three original ordered repeat cases and their
   actual reflected order. No second Law on the transform. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem reject_ordered (hq : IsPrimitiveRoot q 22) (cv : V.card=10) (cw : (Aᶜ).card=10)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ)
    (shape : Three V Aᶜ) (cases' : Tiny.RepeatCases V Aᶜ) : False := by
  unfold Tiny.RepeatCases at cases'
  rcases cases' with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact Tiny.Original.skip_two (A := A) hq cv cw one two (smallBit V)
      shape.1 shape.2.1 u v
  · exact Quintic.no_shared (A := A) hq cv cw one two (smallBit V) (smallBit Aᶜ)
      shape.1 shape.2.1 u v
  · exact Quartic.one_shared (A := A) hq cv cw one two (smallBit V) (smallBit Aᶜ)
      shape.1 shape.2.1 u v

theorem reversed_five (cv : V.card=10) (five : width V=5) :
    width ((freqZeros V)ᶜ) = 5 := by
  have first : (layer V (smallBit V)).card=5 := five
  have second : (layer V (!(smallBit V))).card=5 := by
    have e := other_bit V (smallBit V)
    rw [cv,first] at e
    exact Nat.add_left_cancel (show 5 + (layer V (!(smallBit V))).card = 5+5 from e.symm)
  let d := smallBit ((freqZeros V)ᶜ)
  change (layer (freqZeros V)ᶜ d).card=5
  rw [reversed_layer]
  have bits (u v : Bool) : u=v ∨ u=(!v) := by cases u <;> cases v <;> decide
  rcases bits d (smallBit V) with left | right
  · rw [left]; exact first
  · rw [right]; exact second

theorem exclude_sparse (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0)
    (law : Law (primal q) x) (size : V.card < 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) : False := by
  obtain ⟨cv,profiles⟩ := Tiny.sparse_repeats (A := A) hq nx law size one two
  have cw := (sizes (A := A) law one two).symm.trans cv
  rcases profiles with ⟨shape,bad⟩ | ⟨shape,bad⟩
  · exact reject_ordered (A := A) hq cv cw one two shape bad
  obtain ⟨oy,back⟩ := across_support (A := A) hq one two
  have ct : ((freqZeros V)ᶜ).card = 10 := by
    have card := Fintype.card_congr (reflectedComplement V)
    have gc : Fintype.card G = 22 := ZMod.card 22
    rw [Fintype.card_coe,Fintype.card_coe,Finset.card_compl,gc,cv] at card
    rw [Finset.card_compl,gc,card]
  have pairs : (paired ((freqZeros V)ᶜ)).card = (paired V).card := pair_card V
  have other : Three Aᶜ ((freqZeros V)ᶜ) :=
    ⟨shape.1,reversed_five cv shape.2.1,pairs.le.trans shape.2.2⟩
  refine reject_ordered (A := freqZeros V) hq cw ct oy back other ?_
  unfold Tiny.RepeatCases
  unfold Tiny.RepeatCases at bad
  simpa only [pairs] using bad

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
