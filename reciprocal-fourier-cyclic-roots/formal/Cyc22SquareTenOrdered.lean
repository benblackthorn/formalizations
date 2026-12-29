module

public import Cyc22SquareTenBound

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade

/-- A directed cell with its *second* lost rank unit. -/
@[expose] noncomputable def plate (q : ℂ) : Finset Cell :=
  (positive q 10).filter (fun p => (block q p.1 p.2).rank = 8)

variable {q : ℂ} {p : Cell}

theorem plate_iff (q : ℂ) (p : Cell) :
    p ∈ plate q ↔ p ∈ admitted 10 10 ∧ (block q p.1 p.2).rank = 8 := by
  rw [plate, Finset.mem_filter, positive, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by rw [h.2]; decide⟩,h.2⟩⟩

theorem cut (hq : IsPrimitiveRoot q 22) (h : p ∈ plate q) :
    (low p.1=2 ∧ shared p.2=0 ∧ (low p.2=4 ∨ low p.2=5)) ∨
    (low p.1=3 ∧ shared p.2≤1 ∧ low p.2=5) := by
  obtain ⟨a,r⟩ := (plate_iff q p).mp h
  exact second_loss hq a r

theorem turn (q : ℂ) (p : Cell) (e : p.1.card = p.2.card) :
    (subFourier q p.swap.1 p.swap.2).rank = (subFourier q p.1 p.2).rank := by
  simpa only [Orbit.block_subFourier] using rank_turn q p e

theorem both (hq : IsPrimitiveRoot q 22) (p : Cell) :
    p ∈ twiceLost q 10 ↔ p ∈ plate q ∨ p.swap ∈ plate q := by
  rw [rank_eight q (ten_two hq), loss_directions hq, plate, Finset.mem_filter,
    Finset.mem_filter, Orbit.block_subFourier, Orbit.block_subFourier]
  constructor
  · rintro ⟨h,r⟩
    rcases h with a|a
    · exact .inl ⟨a,r⟩
    · obtain ⟨d,e⟩ := width_cards (Finset.mem_filter.mp a).1
      exact .inr ⟨a,(turn q p (e.trans d.symm)).trans r⟩
  · rintro (⟨a,r⟩|⟨a,r⟩)
    · exact ⟨.inl a,r⟩
    · obtain ⟨d,e⟩ := width_cards (Finset.mem_filter.mp a).1
      exact ⟨.inr a,(turn q p (e.trans d.symm)).symm.trans r⟩

theorem partition (hq : IsPrimitiveRoot q 22) :
    twiceLost q 10 = plate q ∪ (plate q).image Prod.swap ∧
    Disjoint (plate q) ((plate q).image Prod.swap) := by
  constructor
  · apply Finset.ext
    intro p
    rw [both hq, Finset.mem_union, swap_mem]
  · apply Finset.disjoint_left.mpr
    intro p a b
    have r := (plate_iff q _).mp ((swap_mem p _).mp b)
    exact Finset.disjoint_left.mp (no_second_price 10)
      ((plate_iff q _).mp a).1 ((swap_mem p _).mpr r.1)

theorem twice_cards (hq : IsPrimitiveRoot q 22) :
    (twiceLost q 10).card = 2*(plate q).card := by
  obtain ⟨a,b⟩ := partition hq
  have one : Function.Injective (Prod.swap : Cell → Cell) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ e
    have b : (y,x) = (v,u) := e
    exact Prod.ext (congrArg Prod.snd b) (congrArg Prod.fst b)
  rw [a, Finset.card_union_of_disjoint b, Finset.card_image_of_injective _ one, two_mul]

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
