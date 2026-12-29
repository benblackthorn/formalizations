module

public import Cyc22SquareKeelCommonChart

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

theorem closed_exists {L : Shore} {b : Bool} {M N : Finset Key}
    (hi : presents L b M N) (m : M.card=6) (n : N.card=3) (v : (M∩N).card=1) :
    ∃ (y : FullFrame) (a : Head) (r : Fin 5), a.side=some r ∧
      a.ok ∧ rear y.1 (fullMap y) a=L := by
  obtain ⟨h,eq⟩ := Finset.card_eq_one.mp v
  have k : h∈N := (Finset.mem_inter.mp (show h∈M∩N by rw [eq]; simp)).2
  obtain ⟨y,r,bit,c,d⟩ := full_preimage b n k
  obtain ⟨U,e⟩ := back_image (fullMap y) M
  have mv : U.card=6 := by rw [←moved_card (fullMap y) U,e,m]
  have nv : (prongs r).card=3 := by rw [←moved_card (fullMap y) (prongs r),d,n]
  have hv : U∩prongs r={0} := by
    apply travel_cancel (fullMap y)
    rw [move_meet,e,d,base_image,c,eq]
  obtain ⟨a,side,ok,u,w⟩ := closed_head mv nv r rfl hv
  refine ⟨y,a,r,side,ok,?_⟩
  rw [rear,u,w,e,d,bit]
  exact read_bed hi

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
