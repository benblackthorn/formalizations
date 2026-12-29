module

public import Cyc22SquareKeelRoots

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

set_option maxRecDepth 4096 in
/-- Original physical preimages, not a count of the normalization domain. -/
theorem included {q : ℂ} (hq : IsPrimitiveRoot q 22) : tier q 7 5 ⊆ sands∪ponds := by
  intro p hp
  rcases divide hp with ⟨x,y,a,Z,e,d,t⟩|⟨x,y,a,Z,r,e,d,t⟩
  · subst p
    rcases identifiable hq d hp with ⟨i,k⟩|⟨i,k⟩
    · refine Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨(x,y,i), Finset.mem_univ _, ?_⟩))
      change printPair x y.1 (halfMap y) (dry i).1 (dry i).2 = _
      rw [k]
    · have c := (wet_side i)
      rw [k] at c
      change a.side=some (dye i) at c
      rw [e] at c
      cases c
  · subst p
    rcases identifiable hq d hp with ⟨i,k⟩|⟨i,k⟩
    · have c := dry_side i
      rw [k] at c
      change a.side=none at c
      rw [e] at c
      cases c
    · refine Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨(x,y,i), Finset.mem_univ _, ?_⟩))
      change printPair x y.1 (fullMap y) (wet i).1 (wet i).2 = _
      rw [k]

theorem tier75_eq {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    tier q 7 5 = sands∪ponds := Finset.Subset.antisymm (included hq) (arisen hq)

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
