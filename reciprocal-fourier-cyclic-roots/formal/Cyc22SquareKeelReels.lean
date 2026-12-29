module

public import Cyc22SquareKeelPinAxis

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

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

theorem same_axis {a b : Rig} {x y : HalfFrame}
    (k : a.ok) (l : b.ok) (u : a.full=false) (v : b.full=false)
    (c : (a.M∩a.N).card=(b.M∩b.N).card)
    (bit : x.1=y.1)
    (m : travel (halfMap x) a.M=travel (halfMap y) b.M)
    (n : travel (halfMap x) a.N=travel (halfMap y) b.N) :
    x=y := by
  apply half_inverse bit
  calc
    _ = travel (halfMap x) (pinAxis a) := by rw [(halfAxis k u).1]
    _ = travel (halfMap y) (pinAxis b) := by
      unfold pinAxis
      rw [c]
      by_cases r : (b.M∩b.N).card=0
      · rw [ite_eq_left r,ite_eq_left r,move_compl,move_compl,move_union,move_union,m,n]
      · rw [ite_eq_right r,ite_eq_right r,move_meet,move_meet,m,n]
    _ = _ := by rw [(halfAxis l v).1]

theorem full_axis {a b : Rig} {x y : FullFrame}
    (k : a.ok) (l : b.ok) (u : a.full=true) (v : b.full=true)
    (bit : x.1=y.1)
    (m : travel (fullMap x) a.M=travel (fullMap y) b.M)
    (n : travel (fullMap x) a.N=travel (fullMap y) b.N) :
    x=y := by
  obtain ⟨ai,i,an⟩ := fullAxis k u
  obtain ⟨bi,j,bn⟩ := fullAxis l v
  have d : ({x.2.1}:Finset Key)={y.2.1} := by
    calc
      _ = travel (fullMap x) (a.M∩a.N) := by rw [ai,base_image]
      _ = travel (fullMap y) (b.M∩b.N) := by rw [move_meet,move_meet,m,n]
      _ = _ := by rw [bi,base_image]
  refine Loose.frame_rigid (i:=i) (j:=j) bit (by simpa using d) ?_
  rw [←an,←bn,n]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
