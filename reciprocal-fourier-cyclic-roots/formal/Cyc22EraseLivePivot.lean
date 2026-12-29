module

public import Cyc22EraseLiveNoZero

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators
open Cyc22.LengthInterface.Boundary
open Split (tag layer in_layer)
open LiveTwo (rowKeys PivotRows)

variable {q : ℂ} {X Y : Finset G}

/-- Row support with odd layer M plus zero and even layer outside M plus one. -/
@[expose] def rows (M : Finset Key) : Finset G :=
  Finset.univ.filter fun i : G =>
    if (Split.peel i).1 then (show Key from (Split.peel i).2) ∈ insert 0 M
    else (show Key from (Split.peel i).2) ∉ insert 1 M

theorem pivot_bits (p : PivotRows X) :
    layer X true = insert 0 (rowKeys X) ∧
    layer Xᶜ false = insert 1 (rowKeys X) := by
  refine ⟨?_, LiveTwo.missing_row p⟩
  ext x
  erw [Finset.mem_insert]
  exact (LiveTwo.row_rule p x).1

theorem rows_at (M : Finset Key) (b : Bool) (x : Key) :
    tag b x ∈ rows M ↔ (if b then x ∈ insert 0 M else x ∉ insert 1 M) := by
  unfold rows
  erw [Finset.mem_filter, Split.peel_tag]
  simp

theorem at_pivot (p : PivotRows X) : X = rows (rowKeys X) := by
  ext i
  obtain ⟨⟨b,x⟩,rfl⟩ := Split.address.surjective i
  change tag b x ∈ X ↔ tag b x ∈ rows (rowKeys X)
  erw [← in_layer,rows_at]
  cases b
  · change x ∈ layer X false ↔ x ∉ insert 1 (rowKeys X)
    erw [Finset.mem_insert]
    exact (LiveTwo.row_rule p x).2
  · change x ∈ layer X true ↔ x ∈ insert 0 (rowKeys X)
    erw [Finset.mem_insert]
    exact (LiveTwo.row_rule p x).1

/-- First retained four-residue set in the moving sector. -/
abbrev Plus : Finset Key := {3,4,5,9}
/-- Second retained four-residue set in the moving sector. -/
abbrev Minus : Finset Key := {3,7,8,9}

theorem no_quad (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (p : PivotRows X) : rowKeys X ≠ Plus ∧ rowKeys X ≠ Minus := by
  have atM := at_pivot p
  constructor
  · intro e
    erw [e] at atM
    erw [atM] at src
    exact affine_veto hq src (⟨3,15,by decide,by decide⟩,0) (tag true 4) (by decide)
  · intro e
    erw [e] at atM
    erw [atM] at src
    exact affine_veto hq src (⟨3,15,by decide,by decide⟩,20) (tag false 0) (by decide)

theorem pivot_keys (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (p : PivotRows X) (row : (layer X true).card = 5) (col : (layer Y true).card = 4) :
    (rowKeys X).card = 4 ∧ 0 ∉ rowKeys X ∧ 1 ∉ rowKeys X ∧
    squares (rowKeys X) + 2*keySum (rowKeys X)^2 + 2*keySum (rowKeys X) + 1 = 0 := by
  obtain ⟨_,_,a,b⟩ := LiveTwo.row_size (R := X) ⟨by erw [row]; decide, row.le⟩ p
  have on := ((LiveTwo.crossed p 0).1.mpr rfl).2
  refine ⟨by erw [rowKeys,Finset.card_erase_of_mem on,row], a,b,?_⟩
  have hit := physical_moment hq src row col
  obtain ⟨left,right⟩ := pivot_bits p
  unfold RowMoment at hit
  erw [left,right] at hit
  unfold squares keySum at hit ⊢
  simp only [Finset.sum_insert a,Finset.sum_insert b] at hit
  apply cancel 2 _ (by decide)
  calc
    _ = ((1 : Key)^2 + ∑ x ∈ rowKeys X, x^2) + (0^2 + ∑ x ∈ rowKeys X, x^2) +
        ((1 + ∑ x ∈ rowKeys X, x) + (0 + ∑ x ∈ rowKeys X, x))^2 := by ring
    _ = 0 := hit

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
