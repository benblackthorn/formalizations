module

public import Cyc22EraseSplitTags
public import Cyc22EraseSquarePhoto
public import Cyc22NonfitPhysicalGeometry

public section

/- Retain the supplied order of the two shores. The check of a
   one-element image is over two bits and eleven keys only. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt

open Cyc22.Rect.Grading.Over

theorem render (A : Finset G) :
    form false (Split.layer A false) (Split.layer A true) = A := by
  change (Split.layer A false).image (Split.tag false) ∪
    (Split.layer A true).image (Split.tag true) = A
  apply Finset.ext
  intro i
  simp only [Finset.mem_union, Finset.mem_image, Split.in_layer]
  constructor
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> exact hj
  · intro hi
    obtain ⟨⟨d,t⟩,rfl⟩ := Split.address.surjective i
    cases d with
    | false => exact Or.inl ⟨t,hi,rfl⟩
    | true => exact Or.inr ⟨t,hi,rfl⟩

theorem full_fits {q : ℂ} {A V : Finset G} (hq : IsPrimitiveRoot q 22)
    (ca : A.card = 11) (cv : V.card = 11)
    (full : Cyc22.Rect.Grading.Regular.fullSupport q (A,V)) :
    Cyc22.Rect.Grading.fitsBoth (A,V) := by
  have a := read_form false (Split.layer A false) (Split.layer A true)
  have v := read_form false (Split.layer V false) (Split.layer V true)
  rw [render] at a v
  simp only [Cyc22.Rect.Grading.fitsBoth,a.1,v.1,a.2.2,v.2.2]
  have cap (a b c : ℕ) (ha : c < a) (hb : c < b) : max a b + c ≤ a+b := by
    rcases le_total a b with le | le
    · rw [max_eq_right le,Nat.add_comm b c]
      exact Nat.add_le_add_right ha.le _
    · rw [max_eq_left le]
      exact Nat.add_le_add_left hb.le _
  have f := strict_cross hq ca cv full false
  have t := strict_cross hq ca cv full true
  constructor
  · exact (cap _ _ _ f.2 t.2).trans ((Split.split_card A).symm.le.trans (le_max_left _ _))
  · exact (cap _ _ _ f.1 t.1).trans ((Split.split_card V).symm.le.trans (le_max_right _ _))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
