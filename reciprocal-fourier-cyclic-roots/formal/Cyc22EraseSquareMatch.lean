module

import Cyc22EraseOriginalTotal
public import Cyc22EraseSquareCap
public import Cyc22SquareLast

public section

open Cyc22.LengthInterface.Boundary renaming frequency_reverse → undo

open scoped BigOperators

/- Exact same-mark correspondence, not a cardinality supplied from
   a total. No radial nonvanishing or simple loss is asserted. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical
open Cyc22.Rect.Grading.Regular

attribute [local irreducible] roster

variable {q : ℂ}

theorem in_moving (hq : IsPrimitiveRoot q 22) (A V : Finset G) :
    (A,V) ∈ moving q ↔ A.card = 11 ∧ V.card = 11 ∧ fullSupport q (A,V) := by
  rw [moving,Finset.mem_filter,loss_iff]
  constructor
  · rintro ⟨⟨ca,cv,_,_⟩,full⟩
    exact ⟨ca,cv,full⟩
  · rintro ⟨ca,cv,full⟩
    obtain ⟨h,w,line⟩ := (support_read q A V).mp full
    have ten := Split.exact_ten (A := A) (V := V) hq ca cv line.2.1 line.2.2.2
    exact ⟨⟨ca,cv,full_fits hq ca cv full,lt_of_le_of_lt ten.le (by decide : 10 < 11)⟩,full⟩

theorem same_position (hq : IsPrimitiveRoot q 22) (I J : Finset G) :
    (I,freqZeros J) ∈ roster q ↔ (J,Iᶜ) ∈ moving q := by
  rw [member,live_as_square hq,in_moving hq]
  have gc : Fintype.card G = 22 := ZMod.card 22
  have side : I.card = 11 ↔ (Iᶜ).card = 11 := by
    constructor
    · intro h
      rw [Finset.card_compl,gc,h]
    · intro h
      have e := counts I
      rw [h] at e
      exact add_right_cancel (show I.card + 11 = 11 + 11 from e)
  exact ⟨fun h => ⟨h.2.1,side.mp h.1,h.2.2⟩,fun h => ⟨side.mpr h.2.1,h.1,h.2.2⟩⟩

/- Remove the live Euler cells from the inner sum before using a
   coefficient of two. With the entire signed sum the loss is one. -/

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
