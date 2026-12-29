module

public import Cyc22SquareKeelMixed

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

theorem empty_chart {M N : Finset Key} (m : M.card=5) (n : N.card=4)
    (v : (M∩N).card=0) (miss : (M∪N)ᶜ=Y) :
    ∃ a : Plan, a.side=none ∧ a.ok ∧ a.profile.M=M ∧ a.profile.N=N := by
  obtain ⟨Z,s,h⟩ := sort_four N n
  let a : Plan := ⟨none,Z.a,Z.b,Z.c,Z.d⟩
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

theorem empty_preimage {L : Shore} {b : Bool} {M N : Finset Key}
    (hi : presents L b M N) (m : M.card=5) (n : N.card=4) (v : (M∩N).card=0) :
    ∃ (y : HalfFrame) (a : Plan), a.side=none ∧ a.ok ∧ back y.1 (halfMap y) a=L := by
  have t := eleven_keys (M∪N)
  have c := Finset.card_union_add_card_inter M N
  obtain ⟨y,k,h⟩ := half_preimage b (show ((M∪N)ᶜ).card=2 by omega)
  obtain ⟨U,e⟩ := back_image (halfMap y) M
  obtain ⟨V,d⟩ := back_image (halfMap y) N
  have mv : U.card=5 := by rw [←moved_card (halfMap y) U,e,m]
  have nv : V.card=4 := by rw [←moved_card (halfMap y) V,d,n]
  have iv : (U∩V).card=0 := by
    rw [←moved_card (halfMap y) (U∩V),move_meet,e,d,v]
  have hv : (U∪V)ᶜ=Y := by
    apply travel_cancel (halfMap y)
    rw [move_compl,move_union,e,d,h]
  obtain ⟨a,side,ok,u,w⟩ := empty_chart mv nv iv hv
  refine ⟨y,a,side,ok,?_⟩
  rw [back,u,w,e,d,k]
  exact read_bed hi

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
