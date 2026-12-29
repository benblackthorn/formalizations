module

public import Cyc22SquareKeelStamped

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

theorem pin_injective : Function.Injective pin := by
  rintro ⟨x,y,i⟩ ⟨z,w,j⟩ e
  obtain ⟨a,t⟩ := pinned_data i
  obtain ⟨b,u⟩ := pinned_data j
  obtain ⟨l,k⟩ := front_identical (x:=x) (y:=z) t u (congrArg Prod.fst e)
  obtain ⟨r,m,n⟩ := pin_inverse (x:=y) (y:=w) a b
    (pinned_shape i).1 (pinned_shape j).1 (pinned_shape i).2 (congrArg Prod.snd e)
  have ij := pinned_unique i j (Prod.ext m (Prod.ext n k))
  exact Prod.ext l (Prod.ext r ij)

set_option maxRecDepth 4096 in
theorem no_common : Disjoint sheets pins := by
  apply Finset.disjoint_left.mpr
  intro p s t
  unfold sheets at s
  unfold pins at t
  obtain ⟨x,_,hx⟩ := (Finset.mem_image (f := ink) (s := Finset.univ)).mp s
  obtain ⟨y,_,hy⟩ := (Finset.mem_image (f := pin) (s := Finset.univ)).mp t
  exact rear_disjoint (x:=x.2.1) (y:=y.2.1)
    (plain_data x.2.2).1 (pinned_data y.2.2).1
    (plain_shape x.2.2) (pinned_shape y.2.2).1 (congrArg Prod.snd (hx.trans hy.symm))

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
