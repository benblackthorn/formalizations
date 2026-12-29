module

public import Cyc22SquareClean

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

/-- Literal W_m: both orders of every fitted pair at this width,
with no adjacency or isolation test. -/
@[expose] noncomputable def width (m : ℕ) : Finset Cell :=
  squares.filter fun p => p.1.card=m

/-- Total contribution from the cells at a prescribed width. -/
@[expose] noncomputable def Wt (q : ℂ) (m : ℕ) : ℤ :=
  ∑ p∈width m,contribution q p

theorem width_iff (p : Cell) (m : ℕ) :
    p∈width m ↔ p.1.card=m ∧ p.2.card=m ∧ fitsBoth p := by
  rw [width,Finset.mem_filter,squares_read]
  constructor
  · rintro ⟨⟨f,g⟩,a⟩
    exact ⟨a,g.symm.trans a,f⟩
  · rintro ⟨a,b,f⟩
    exact ⟨⟨f,a.trans b.symm⟩,a⟩

theorem charged_width (p : Cell) (m : ℕ) :
    p ∈ paired (admitted m m) ↔ p ∈ paired selected ∧ p.1.card=m := by
  simp only [paired,Finset.mem_union,swap_mem,selected_original]
  constructor
  · rintro (⟨a,g⟩|⟨a,g⟩)
    · exact ⟨.inl a,g⟩
    · exact ⟨.inr a,((selected_iff p.swap).mp a).1.symm.trans g⟩
  · rintro ⟨a|a,g⟩
    · exact .inl ⟨a,g⟩
    · exact .inr ⟨a,((selected_iff p.swap).mp a).1.trans g⟩

theorem charged_inside (m : ℕ) : paired (admitted m m) ⊆ width m := by
  intro p h
  obtain ⟨a,g⟩ := (charged_width p m).mp h
  exact Finset.mem_filter.mpr ⟨inside a,g⟩

theorem no_second_price (m : ℕ) :
    Disjoint (admitted m m) ((admitted m m).image Prod.swap) := by
  apply Finset.disjoint_left.mpr
  intro p h k
  apply Finset.disjoint_left.mp separate ((selected_original m p).mp h).1
  exact (swap_mem p _).mpr ((selected_original m p.swap).mp ((swap_mem p _).mp k)).1

end Regular

end Grading

end Cyc22.Rect
