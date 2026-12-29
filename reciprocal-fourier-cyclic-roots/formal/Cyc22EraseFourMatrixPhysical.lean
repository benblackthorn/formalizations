module

import Cyc22EraseFourFit
public import Cyc22EraseFourMatrixScreen
public import Cyc22EraseFourThirtyOneLift
public import Cyc22EraseSquareWall
public import Cyc22SquareValue

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Direct
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Sound Recover
open Cyc22.Rect.Grading.Regular

attribute [local irreducible] rankTen roster

variable {q : ℂ}

/-- The sign chooses a forced zero: one dropped coordinate or one extra row. -/
theorem reject_code (hq : IsPrimitiveRoot q 22) (a : Code) :
    Reject q (emit a).1 (emit a).2 := by
  rcases a with ⟨o,r,k,s,w,g,j⟩
  have z : Reject q (wider r s w) (narrower k s g j) := by
    cases s
    · have d := (on_pair hq r k w g j).2
      apply Sound.opposite
      exact excluded (wide_sizes r false w).1 d.active d.off d.vanishes
        (Or.inl ⟨_,d.present,d.drop⟩)
    · have e := (on_pair hq r k w g j).1
      exact excluded (narrow_sizes k true g j).1 e.active e.off e.vanishes
        (Or.inr ⟨_,e.absent,e.extra⟩)
  cases o
  · exact z
  · exact Sound.opposite z

theorem read_code (hq : IsPrimitiveRoot q 22) (a : Code) :
    emit a ∈ rankTen q ∧ ((emit a).2ᶜ, freqZeros (emit a).1) ∉ roster q := by
  have z := reject_code hq a
  have mem : emit a ∈ rankTen q := by
    rw [ten_address hq, loss_iff]
    exact ⟨(emit_data a).1,(emit_data a).2.1,Sound.fit a,z.1⟩
  refine ⟨mem,?_⟩
  have ten : (subFourier q (emit a).1 (emit a).2).rank = 10 := by
    rw [ten_address hq,eleven_iff hq] at mem
    exact mem.2.2.2
  intro pos
  have m := (same_position hq (emit a).2ᶜ (emit a).1).mp pos
  rw [compl_compl] at m
  exact z.2 ten ((in_moving hq (emit a).1 (emit a).2).mp m).2.2

/-- No convention link, supplied rank, template or classification premise. -/
theorem physical (hq : IsPrimitiveRoot q 22) : Physical q where
  positive a := (read_code hq a).1
  exhaustive p tag mem := recover_original (screened hq p tag mem)
  failure a := (read_code hq a).2

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Direct
end
