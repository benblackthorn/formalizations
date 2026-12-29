module

import Cyc22LiveMove
public import Cyc22EraseSplitHole

public section

/- A defect at least two on exact eleven-by-eleven supports must
   have short sizes three and five, in the indicated original order. -/
open Cyc22.LengthInterface.Boundary renaming freq_count → reflected_card

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem strict_bit (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) (b : Bool) :
    dim q A V + 1 ≤ (layer V b).card := by
  obtain ⟨mx,my⟩ := mixed_eleven (A := A) hq ca cv one two
  by_cases e : (paired Aᶜ).card = 0
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (mx b)
    have gc : Fintype.card G = 22 := ZMod.card 22
    have cw : (Aᶜ).card = 11 := by rw [Finset.card_compl,gc,ca]
    exact Disjoint.delete_one hq A V e cw cv my b i hi
  · have h := (bit_bound (A := A) hq ca cv one two b).2
    change dim q A V ≤ (layer V b).card - (paired Aᶜ).card at h
    have pos := mx b
    exact lt_of_le_of_lt h (Nat.sub_lt pos (Nat.pos_of_ne_zero e))

/-- Width-three and width-five case with at most one pair in the second support. -/
@[expose] def Three (V W : Finset G) : Prop :=
  width V = 3 ∧ width W = 5 ∧ (paired W).card ≤ 1

theorem rank_three (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ)
    (defect : 2 ≤ dim q A V) : Three V Aᶜ ∨ Three Aᶜ V := by
  have short : dim q A V + 1 ≤ width V :=
    strict_bit (A := A) hq ca cv one two (smallBit V)
  have gc : Fintype.card G = 22 := ZMod.card 22
  have cw : (Aᶜ).card = 11 := by rw [Finset.card_compl,gc,ca]
  obtain ⟨oy,back⟩ := across_support (A := A) hq one two
  have other : dim q (freqZeros V) Aᶜ + 1 ≤ width Aᶜ :=
    strict_bit (A := freqZeros V) hq (reflected_card cv) cw oy back (smallBit Aᶜ)
  rw [← across hq A V] at other
  have r := rank_shape (A := A) hq ca cv one two defect
  unfold Hard at r
  rcases r with (⟨a,_⟩ | s) | (⟨a,_⟩ | s)
  · linarith only [a,short,defect]
  · exact Or.inl s
  · linarith only [a,other,defect]
  · exact Or.inr s

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
