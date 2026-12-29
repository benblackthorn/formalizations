module

public import Cyc22SquareKeelOpenChart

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

theorem closed_head {M N : Finset Key} (m : M.card=6) (n : N.card=3)
    (r : Fin 5) (tip : N=prongs r) (touch : M∩N={0}) :
    ∃ a : Head, a.side=some r ∧ a.ok ∧ a.profile.M=M ∧ a.profile.N=N := by
  have s0 := eleven_keys (M∪N)
  have u := Finset.card_union_add_card_inter M N
  rw [touch,Finset.card_singleton] at u
  obtain ⟨i,j,w,s,h⟩ := sort_three (M∪N)ᶜ (by omega)
  let a : Head := ⟨some r,i,j,w⟩
  have an : a.profile.N=N := tip.symm
  have ah : a.profile.holes=(M∪N)ᶜ := by
    change ({w,i,j}:Finset Key)=_
    rw [h]
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm]
  have am : a.profile.M=M := by
    change insert 0 (a.profile.holes ∪ a.profile.N)ᶜ=M
    rw [an,ah]
    exact common_recover touch
  have ne := head_three (a:=a) s
  refine ⟨a,rfl,⟨s,?_⟩,am,an⟩
  unfold Profile.check
  rw [am,an,m,n,ah]
  exact ⟨rfl,rfl,ne.1,rfl,touch,ne.2.1.symm,ne.2.2.symm⟩

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
