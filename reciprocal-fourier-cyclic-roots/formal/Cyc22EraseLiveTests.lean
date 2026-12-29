module

public import Cyc22EraseLiveLeft

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical

variable {q : ℂ} {R C : Finset G}

/-- Size and avoidance conditions on the middle set and two distinct keys. -/
@[expose] def Keys (M : Finset K11) (l m : K11) : Prop :=
  2 ≤ M.card ∧ M.card ≤ 4 ∧ 0 ∉ M ∧ 1 ∉ M ∧
  l ≠ m ∧ l ≠ 0 ∧ l ≠ 1 ∧ m ≠ 0 ∧ m ≠ 1

/-- Equal nonzero flux with nonzero corrected value and unequal masses. -/
@[expose] def FlagsAt (q : ℂ) (M : Finset K11) (l m : K11) : Prop :=
  flux q M l = flux q M m ∧
  flux q M l ≠ 0 ∧ flux q M l + (1 - Split.Dyad.chi q 1) ≠ 0 ∧
  mass q M l ≠ mass q M m

theorem selection (hq : IsPrimitiveRoot q 22) (src : Live q R C)
    (wide : Wide R) (r : PivotRows R) (c : Columns C) :
    ∃ l m : K11, holes C = {l,m} ∧ Keys (rowKeys R) l m ∧ FlagsAt q (rowKeys R) l m := by
  obtain ⟨a, b, nz, no⟩ := row_size wide r
  obtain ⟨two, z, o⟩ := hole_size src.2.1 c
  obtain ⟨l, m, ne, mask⟩ := Finset.card_eq_two.mp two
  have left : l ∈ holes C := by rw [mask]; simp
  have right : m ∈ holes C := by rw [mask]; simp
  have keys : Keys (rowKeys R) l m := by
    refine ⟨a,b,nz,no,ne,?_,?_,?_,?_⟩
    · intro e; exact z (e ▸ left)
    · intro e; exact o (e ▸ left)
    · intro e; exact z (e ▸ right)
    · intro e; exact o (e ▸ right)
  obtain ⟨h, w, line⟩ := src.2.2.2
  obtain ⟨same, first, second⟩ := right_filter hq r c line left right
  exact ⟨l,m,mask,keys,same,first,second,left_filter hq r c line ne mask⟩

theorem read_selected (hq : IsPrimitiveRoot q 22) (src : Live q R C)
    (wide : Wide R) (r : PivotRows R) (c : Columns C)
    (list : ∀ M l m, Keys M l m → FlagsAt q M l m →
      ∃ i : Narrow.Index, M = Narrow.M i ∧ ({l,m} : Finset K11) = Narrow.H i) :
    ∃ i : Narrow.Index, rowKeys R = Narrow.M i ∧ holes C = Narrow.H i := by
  obtain ⟨l,m,mask,keys,flags⟩ := selection hq src wide r c
  obtain ⟨i,rows,cols⟩ := list _ _ _ keys flags
  exact ⟨i,rows,mask.trans cols⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
