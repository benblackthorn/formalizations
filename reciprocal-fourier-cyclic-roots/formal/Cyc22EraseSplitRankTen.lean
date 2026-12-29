module

import Cyc22LiveMove
public import Cyc22EraseSplitOne

public section

/- Original labels A and V. Reverse orientation uses the positive
   wave and reflected support, not an unproved symmetry at fixed q. -/
open Cyc22.LengthInterface.Boundary renaming freq_count → reflected_card
open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem reversed_layer (V : Finset G) (d : Bool) :
    (layer (freqZeros V)ᶜ d).card = (layer V d).card := by
  have label (i : Key) : i ∈ layer (freqZeros V)ᶜ d ↔ reverseKey i ∈ layer V d := by
    simp only [in_layer,Finset.mem_compl,in_freqZeros,reverse_tag,not_not]
  let e : ↥(layer (freqZeros V)ᶜ d) ≃ ↥(layer V d) := {
    toFun := fun i => ⟨reverseKey i.val,(label i.val).mp i.property⟩
    invFun := fun j => ⟨reverseKey j.val,(label _).mpr (by
      rw [reverse_twice]; exact j.property)⟩
    left_inv := fun i => Subtype.ext (reverse_twice i.val)
    right_inv := fun j => Subtype.ext (reverse_twice j.val) }
  have h := Fintype.card_congr e
  rwa [Fintype.card_coe,Fintype.card_coe] at h

theorem bound (hq : IsPrimitiveRoot q 22) (A V : Finset G) (z : G → ℂ)
    (ca : A.card = 11) (cv : V.card = 11)
    (one : ExactSupport z V) (two : ExactSupport (wave q z) Aᶜ) :
    dim q A V ≤ 1 := by
  by_contra bad
  have defect : 2 ≤ dim q A V := Nat.lt_of_not_le bad
  have gc : Fintype.card G = 22 := ZMod.card 22
  have cw : (Aᶜ).card = 11 := by rw [Finset.card_compl,gc,ca]
  rcases rank_three (A := A) hq ca cv one two defect with h | h
  · exact Trace.no_triple hq defect cv cw h.2.2 (smallBit V) (smallBit Aᶜ)
      h.1 h.2.1
  · have dt : 2 ≤ dim q (freqZeros V) Aᶜ := by rwa [← across hq A V]
    have ct : ((freqZeros V)ᶜ).card = 11 := by
      rw [Finset.card_compl,gc,reflected_card cv]
    have lim : (paired (freqZeros V)ᶜ).card ≤ 1 :=
      (pair_card V).le.trans h.2.2
    exact Trace.no_triple hq dt cw ct lim (smallBit Aᶜ) (smallBit V)
      h.1 ((reversed_layer V (smallBit V)).trans h.2.1)

theorem exact_ten (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) :
    (subFourier q A V).rank = 10 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < V.card by rw [cv]; decide)
  have nx : x ≠ 0 := fun e => (one i).mpr hi (congrFun e i)
  have pos := positive (A := A) nx one two
  have cap := bound hq A V x ca cv one two
  have size := read_rank q A V
  have u : dim q A V = 1 := Nat.le_antisymm cap pos
  rw [u,cv] at size
  exact Nat.add_right_cancel (show (subFourier q A V).rank + 1 = 10 + 1 from size)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
