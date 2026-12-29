module

public import Cyc22SquareKeelLanding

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

theorem open_head {M N : Finset Key} (m : M.card=6) (n : N.card=3)
    (v : (M∩N).card=0) (miss : (M∪N)ᶜ=Y) :
    ∃ a : Head, a.side=none ∧ a.ok ∧ a.profile.M=M ∧ a.profile.N=N := by
  obtain ⟨i,j,w,s,h⟩ := sort_three N n
  let a : Head := ⟨none,i,j,w⟩
  have an : a.profile.N=N := h.symm
  have ah : a.profile.holes=Y := rfl
  have am : a.profile.M=M := by
    change (a.profile.holes ∪ a.profile.N)ᶜ=M
    rw [an,ah,←miss]
    exact clear_recover v
  refine ⟨a,rfl,⟨s,?_⟩,am,an⟩
  unfold Profile.check
  rw [am,an,m,n,miss,ah]
  exact ⟨rfl,rfl,(by decide : (1:Key)≠10),rfl,v⟩

theorem open_exists {L : Shore} {b : Bool} {M N : Finset Key}
    (hi : presents L b M N) (m : M.card=6) (n : N.card=3) (v : (M∩N).card=0) :
    ∃ (y : HalfFrame) (a : Head), a.side=none ∧ a.ok ∧ rear y.1 (halfMap y) a=L := by
  have t := eleven_keys (M∪N)
  have c := Finset.card_union_add_card_inter M N
  obtain ⟨y,k,h⟩ := half_preimage b (show ((M∪N)ᶜ).card=2 by omega)
  obtain ⟨U,e⟩ := back_image (halfMap y) M
  obtain ⟨V,d⟩ := back_image (halfMap y) N
  have mv : U.card=6 := by rw [←moved_card (halfMap y) U,e,m]
  have nv : V.card=3 := by rw [←moved_card (halfMap y) V,d,n]
  have iv : (U∩V).card=0 := by
    rw [←moved_card (halfMap y) (U∩V),move_meet,e,d,v]
  have hv : (U∪V)ᶜ=Y := by
    apply travel_cancel (halfMap y)
    rw [move_compl,move_union,e,d,h]
  obtain ⟨a,side,ok,u,w⟩ := open_head mv nv iv hv
  refine ⟨y,a,side,ok,?_⟩
  rw [rear,u,w,e,d,k]
  exact read_bed hi

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
