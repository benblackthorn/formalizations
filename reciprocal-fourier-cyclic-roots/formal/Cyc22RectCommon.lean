module

public import Cyc22RectMerge

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

variable {X Y M N : Finset Key} {u v : Key → ℂ} {q : ℂ}

theorem shared_rows (hq : IsPrimitiveRoot q 22) (law : ThreeLaw q X Y M N u v)
    (cover : (X ∪ Y).card≤M.card) (room : (X ∩ Y).card≤N.card) :
    dead X Y u v := by
  have off := extinguish_union hq law cover
  have common := extinguish hq room (compressed law off)
  constructor
  · intro x hx
    have d := off x (Finset.mem_union.mpr (.inl hx))
    have r : pad Y v x=0 := by
      by_cases h : x ∈ Y
      · rw [pad,ite_eq_left h]
        exact common x (Finset.mem_inter.mpr ⟨hx,h⟩)
      · rw [pad,ite_eq_right h]
    rw [merged,r,add_zero,pad,ite_eq_left hx] at d
    exact d
  · intro y hy
    by_cases h : y ∈ X
    · exact common y (Finset.mem_inter.mpr ⟨h,hy⟩)
    · have d := off y (Finset.mem_union.mpr (.inr hy))
      simpa only [merged,pad,ite_eq_right h,ite_eq_left hy,zero_add] using d

/-- All comparable layer sizes, without overlap assumptions.
When the long row layer has eleven keys the long target is all
keys too; use genuine inversion, not degree ten of the residue. -/
theorem aligned (hq : IsPrimitiveRoot q 22) (law : ThreeLaw q X Y M N u v)
    (ord : Y.card≤X.card) (long : X.card≤M.card) (short : Y.card≤N.card) :
    dead X Y u v := by
  by_cases cut : X.card≤10
  · exact aligned_under hq law ord long short cut
  · have cap := rect_cap11 (X ∪ Y)
    have small : (X ∩ Y).card≤Y.card :=
      Finset.card_le_card fun _ h => (Finset.mem_inter.mp h).2
    exact shared_rows hq law (by omega) (small.trans short)

theorem rank_of_dead (hq : IsPrimitiveRoot q 22) {L H : Shore} {l f : Bool}
    (lo : presents L l X Y) (hi : presents H f M N)
    (all : ∀ u v : Key → ℂ, ThreeLaw q X Y M N u v → dead X Y u v) :
    (block q L H).rank=L.card := by
  apply le_antisymm (rect_row_bound q L H)
  by_contra bad
  obtain ⟨u,v,nz,law⟩ := Back.back_load hq lo hi (by omega)
  obtain ⟨a,b⟩ := all u v law
  rcases nz with ⟨x,h,ne⟩|⟨y,h,ne⟩
  · exact ne (a x h)
  · exact ne (b y h)

end Cyc22.Rect
