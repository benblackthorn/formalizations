module

public import Cyc22SquareKeelVacant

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

theorem joint_pull {x y : FullFrame} {a c : Plan} {i j : Fin 12}
    (u : a.ok) (v : c.ok) (su : a.side=some i) (sv : c.side=some j)
    (e : back x.1 (fullMap x) a=back y.1 (fullMap y) c) :
    x=y ∧ a.profile.M=c.profile.M ∧ a.profile.N=c.profile.N := by
  obtain ⟨b,l,m⟩ := back_identical u v e
  obtain ⟨ip,uf⟩ := join_read u su
  obtain ⟨jp,vf⟩ := join_read v sv
  have z : ({x.2.1}:Finset Key)={y.2.1} := by
    calc
      _ = travel (fullMap x) (a.profile.M∩a.profile.N) := by rw [ip,base_image]
      _ = travel (fullMap y) (c.profile.M∩c.profile.N) := by rw [move_meet,move_meet,l,m]
      _ = _ := by rw [jp,base_image]
  have n : x=y := by
    refine frame_rigid (i:=i) (j:=j) b (by simpa using z) ?_
    rw [←uf,←vf,m]
  subst y
  exact ⟨rfl,travel_cancel _ l,travel_cancel _ m⟩

theorem separate_rear {x : HalfFrame} {y : FullFrame} {a c : Plan} {j : Fin 12}
    (u : a.ok) (v : c.ok) (su : a.side=none) (sv : c.side=some j) :
    back x.1 (halfMap x) a≠back y.1 (fullMap y) c := by
  intro e
  obtain ⟨_,l,m⟩ := back_identical u v e
  have n := (vacant_read u su).1
  rw [←moved_card (halfMap x) (a.profile.M∩a.profile.N),move_meet,l,m,←move_meet,
    moved_card,(join_read v sv).1,Finset.card_singleton] at n
  exact Nat.one_ne_zero n

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
