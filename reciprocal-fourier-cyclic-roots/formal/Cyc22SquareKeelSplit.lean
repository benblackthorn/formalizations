module

public import Cyc22SquareKeelTier

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem by_direction (q : ℂ) :
    positive q 9=leading q ∪ (tier q 7 6 ∪ (tier q 7 5 ∪ tier q 6 5)) := by
  ext p
  simp only [Finset.mem_union, tier_read, leading, Finset.mem_filter]
  constructor
  · intro h
    rcases senses h with e|e|e|e
    · exact .inl ⟨h,e⟩
    · exact .inr (.inl ⟨h,e⟩)
    · exact .inr (.inr (.inl ⟨h,e⟩))
    · exact .inr (.inr (.inr ⟨h,e⟩))
  · rintro (h|h|h|h) <;> exact h.1

theorem distinct_end (q : ℂ) : Disjoint (tier q 7 5) (tier q 6 5) := by
  apply Finset.disjoint_left.mpr
  intro p a b
  obtain ⟨_,u,_⟩ := (tier_read _ _ _ _).mp a
  obtain ⟨_,v,_⟩ := (tier_read _ _ _ _).mp b
  omega

end Keel

end Regular

end Grading

end Cyc22.Rect
