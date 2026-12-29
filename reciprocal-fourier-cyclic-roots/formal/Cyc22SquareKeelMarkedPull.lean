module

public import Cyc22SquareKeelLatch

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

theorem shared_preimage {L : Shore} {b : Bool} {M N : Finset Key}
    (hi : presents L b M N) (m : M.card=5) (n : N.card=4) (v : (M∩N).card=1) :
    ∃ (y : FullFrame) (a : Plan) (r : Fin 12), a.side=some r ∧
      a.ok ∧ back y.1 (fullMap y) a=L := by
  obtain ⟨h,eq⟩ := Finset.card_eq_one.mp v
  have k : h∈N := (Finset.mem_inter.mp (show h∈M∩N by rw [eq]; simp)).2
  obtain ⟨y,r,bit,c,d⟩ := common_chart b n k
  obtain ⟨U,e⟩ := back_image (fullMap y) M
  have mv : U.card=5 := by rw [←moved_card (fullMap y) U,e,m]
  have nv : ((reed r).keys).card=4 := by rw [←moved_card (fullMap y) ((reed r).keys),d,n]
  have hv : U∩(reed r).keys={0} := by
    apply travel_cancel (fullMap y)
    rw [move_meet,e,d,base_image,c,eq]
  obtain ⟨a,side,ok,u,w⟩ := shared_chart mv nv r rfl hv
  refine ⟨y,a,r,side,ok,?_⟩
  rw [back,u,w,e,d,bit]
  exact read_bed hi

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
