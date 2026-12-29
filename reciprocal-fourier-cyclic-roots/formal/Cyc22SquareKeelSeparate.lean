module

public import Cyc22SquareKeelSplit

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

theorem distinct_second (q : ℂ) :
    Disjoint (tier q 7 6) (tier q 7 5 ∪ tier q 6 5) := by
  apply Finset.disjoint_left.mpr
  intro p a b
  obtain ⟨_,_,u⟩ := (tier_read _ _ _ _).mp a
  rcases Finset.mem_union.mp b with e|e
  · obtain ⟨_,_,v⟩ := (tier_read _ _ _ _).mp e
    omega
  · obtain ⟨_,_,v⟩ := (tier_read _ _ _ _).mp e
    omega

theorem distinct_first (q : ℂ) :
    Disjoint (leading q) (tier q 7 6 ∪ (tier q 7 5 ∪ tier q 6 5)) := by
  apply Finset.disjoint_left.mpr
  intro p a b
  have u : high p.1=8 := (Finset.mem_filter.mp a).2
  simp only [Finset.mem_union,tier_read] at b
  rcases b with ⟨_,v,_⟩|⟨_,v,_⟩|⟨_,v,_⟩ <;> omega

end Keel

end Regular

end Grading

end Cyc22.Rect
