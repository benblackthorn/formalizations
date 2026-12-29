module

public import Cyc22EraseLiveStrip

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical

private abbrev Board (M : Finset K11) : Prop :=
  ∀ l : K11, l ≠ 0 → l ≠ 1 → ∀ m : K11, m ≠ 0 → m ≠ 1 → l ≠ m →
    Tickets M l m → ∃ i : Narrow.Index, M = Narrow.M i ∧ ({l,m} : Finset K11) = Narrow.H i

private theorem mark25 : Board {2,5} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark27 : Board {2,7} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem markX5 : Board {10,5} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem markX7 : Board {10,7} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark485 : Board {4,8,5} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark487 : Board {4,8,7} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark246 : Board {2,4,6} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark286 : Board {2,8,6} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem markX46 : Board {10,4,6} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem markX86 : Board {10,8,6} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark2X57 : Board {2,10,5,7} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark2X34 : Board {2,10,3,4} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark2X38 : Board {2,10,3,8} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark2X94 : Board {2,10,9,4} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark2X98 : Board {2,10,9,8} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark3926 : Board {3,9,2,6} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark39X6 : Board {3,9,10,6} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark3945 : Board {3,9,4,5} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark3947 : Board {3,9,4,7} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark3985 : Board {3,9,8,5} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem mark3987 : Board {3,9,8,7} := by
  intro l z o
  rcases digits l z o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem from_strip {M : Finset K11} (h : Strip M) : Board M := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mark25
  · exact mark27
  · exact markX5
  · exact markX7
  · exact mark485
  · exact mark487
  · exact mark246
  · exact mark286
  · exact markX46
  · exact markX86
  · exact mark2X57
  · exact mark2X34
  · exact mark2X38
  · exact mark2X94
  · exact mark2X98
  · exact mark3926
  · exact mark39X6
  · exact mark3945
  · exact mark3947
  · exact mark3985
  · exact mark3987

theorem classify {q : ℂ} (hq : IsPrimitiveRoot q 22) (M : Finset K11) (l m : K11)
    (keys : Keys M l m) (flags : FlagsAt q M l m) :
    ∃ i : Narrow.Index, M = Narrow.M i ∧ ({l,m} : Finset K11) = Narrow.H i := by
  have test := tickets hq keys flags
  have cert := from_strip (candidates keys test)
  obtain ⟨_,_,_,_,ne,lz,lo,mz,mo⟩ := keys
  exact cert l lz lo m mz mo ne test

theorem one (q : ℂ) (hq : IsPrimitiveRoot q 22) (R C : Finset G)
    (src : Live q R C) (wide : Wide R) (r : PivotRows R) (c : Columns C) :
    ∃ i : Narrow.Index, rowKeys R = Narrow.M i ∧ holes C = Narrow.H i :=
  read_selected hq src wide r c (classify hq)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
