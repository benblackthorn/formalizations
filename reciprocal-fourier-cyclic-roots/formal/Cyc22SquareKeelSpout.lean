module

public import Cyc22SquareKeelSill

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

theorem traceWet_injective : Function.Injective traceWet := by
  rintro ⟨x,y,i⟩ ⟨z,w,j⟩ e
  obtain ⟨a,t⟩ := wet_ok i
  obtain ⟨b,u⟩ := wet_ok j
  obtain ⟨l,k⟩ := front_identical (x:=x) (y:=z) t u (congrArg Prod.fst e)
  obtain ⟨r,m,n⟩ := joint_pull (x:=y) (y:=w) a b
    (wet_side i) (wet_side j) (congrArg Prod.snd e)
  have ij := wet_unique i j (Prod.ext m (Prod.ext n k))
  exact Prod.ext l (Prod.ext r ij)

set_option maxRecDepth 4096 in
theorem rainfall : Disjoint sands ponds := by
  apply Finset.disjoint_left.mpr
  intro p s t
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp s
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp t
  exact separate_rear (x:=x.2.1) (y:=y.2.1)
    (dry_ok x.2.2).1 (wet_ok y.2.2).1
    (dry_side x.2.2) (wet_side y.2.2) (congrArg Prod.snd (hx.trans hy.symm))

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
