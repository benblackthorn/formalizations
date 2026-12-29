module

import Cyc22EraseSquareMatch
public import Cyc22EraseWallEqual

public section

/- A tag describes the narrow and wide shores, but its fibre is a
   set of ORDERED original addresses, never a set of orbit classes. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical
open Cyc22.Rect.Grading.Regular

attribute [local irreducible] rankTen roster

variable {q : ℂ} {A V : Finset G}

/-- Two minority sizes and two paired counts labeling a wall sector. -/
abbrev WallTag := ℕ × ℕ × ℕ × ℕ

/-- Wall tag with the smaller minority size first. -/
@[expose] def sectorKey (p : Finset G × Finset G) : WallTag :=
  if minoritySize p.1 < minoritySize p.2 then
    (minoritySize p.1,minoritySize p.2,(Split.paired p.1).card,(Split.paired p.2).card)
  else
    (minoritySize p.2,minoritySize p.1,(Split.paired p.2).card,(Split.paired p.1).card)

/-- Size and separation bounds on the four coordinates of a wall tag. -/
@[expose] def permitted (z : WallTag) : Prop :=
  2 ≤ z.1 ∧ z.1 < z.2.1 ∧ z.2.1 ≤ 5 ∧ z.2.2.1 ≤ z.1 ∧ z.2.2.2 < z.1 ∧
    z.2.2.1 ≠ z.2.2.2

/-- Finite enumeration of the candidate sector labels. -/
@[expose] def wallTags : Finset WallTag :=
  ((Finset.univ : Finset (Fin 5 × Fin 6 × Fin 5 × Fin 4)).image
    (fun t => (t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.val))).filter permitted

theorem tag_iff (z : WallTag) : z ∈ wallTags ↔ permitted z := by
  rw [wallTags,Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨b,d,u,v⟩ := z
  change 2 ≤ b ∧ b < d ∧ d ≤ 5 ∧ u ≤ b ∧ v < b ∧ u ≠ v at h
  have b5 : b < 5 := lt_of_lt_of_le h.2.1 h.2.2.1
  have d6 : d < 6 := Nat.lt_succ_of_le h.2.2.1
  have u5 : u < 5 := lt_of_le_of_lt h.2.2.2.1 b5
  have v4 : v < 4 := lt_of_lt_of_le h.2.2.2.2.1 (Nat.le_of_lt_succ b5)
  exact Finset.mem_image.mpr
    ⟨(⟨b,b5⟩,⟨d,d6⟩,⟨u,u5⟩,⟨v,v4⟩),Finset.mem_univ _,rfl⟩

theorem wall_tag (hq : IsPrimitiveRoot q 22) (p : Finset G × Finset G)
    (hit : p ∈ rankTen q) : sectorKey p ∈ wallTags := by
  obtain ⟨A,V⟩ := p
  obtain ⟨a,v,ne,left,right,ma,mv⟩ := limits hq hit
  have diff := unequal_repeats hq hit
  rw [tag_iff]
  by_cases h : minoritySize A < minoritySize V
  · rw [sectorKey,ite_eq_left h]
    exact ⟨a,h,mv,inside_minority A,right,diff⟩
  · rw [sectorKey,ite_eq_right h]
    exact ⟨v,lt_of_le_of_ne (le_of_not_gt h) ne.symm,ma,inside_minority V,left,Ne.symm diff⟩

/-- Moving pairs having the specified wall tag. -/
@[expose] def motionCell (q : ℂ) (z : WallTag) : Finset (Finset G × Finset G) :=
  (moving q).filter (fun p => sectorKey p = z)

theorem motion_read (hq : IsPrimitiveRoot q 22) (z : WallTag) :
    (A,V) ∈ motionCell q z ↔ ((A,V) ∈ rankTen q ∧ Moves q A V) ∧ sectorKey (A,V) = z := by
  have read := same_position hq Vᶜ A
  rw [compl_compl] at read
  rw [motionCell,Finset.mem_filter]
  constructor
  · rintro ⟨mem,tag⟩
    have ten : (A,V) ∈ rankTen q := by
      rw [ten_address hq]
      rw [moving,Finset.mem_filter] at mem
      exact mem.1
    exact ⟨⟨ten,(ten_moves hq A V ten).mp (read.mpr mem)⟩,tag⟩
  · rintro ⟨⟨ten,move⟩,tag⟩
    exact ⟨read.mp ((ten_moves hq A V ten).mpr move),tag⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
