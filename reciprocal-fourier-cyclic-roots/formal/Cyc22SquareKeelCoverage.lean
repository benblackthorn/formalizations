module

public import Cyc22SquareKeelAdverse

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

set_option maxRecDepth 4096 in
/-- Original physical preimages, not a count of the normalization domain. -/
theorem covered {q : ℂ} (hq : IsPrimitiveRoot q 22) : tier q 7 6 ⊆ sheets∪pins := by
  intro p hp
  rcases partition hp with ⟨x,y,a,Z,e,d,t⟩|⟨x,y,a,Z,r,e,d,t⟩
  · subst p
    rcases nominated hq d hp with ⟨i,k⟩|⟨i,k⟩
    · refine Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨(x,y,i), Finset.mem_univ _, ?_⟩))
      change issue x y.1 (halfMap y) (plain i).1 (plain i).2 = _
      rw [k]
    · have c := (pinned_shape i).1
      rw [k] at c
      change a.side=some (anchor i) at c
      rw [e] at c
      cases c
  · subst p
    rcases nominated hq d hp with ⟨i,k⟩|⟨i,k⟩
    · have c := plain_shape i
      rw [k] at c
      change a.side=none at c
      rw [e] at c
      cases c
    · refine Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨(x,y,i), Finset.mem_univ _, ?_⟩))
      change issue x y.1 (fullMap y) (pinned i).1 (pinned i).2 = _
      rw [k]

theorem tier_eq {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    tier q 7 6 = sheets∪pins := Finset.Subset.antisymm (covered hq) (issued hq)

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
