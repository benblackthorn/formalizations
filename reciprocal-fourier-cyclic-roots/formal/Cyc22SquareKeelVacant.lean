module

public import Cyc22SquareKeelBranch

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

theorem vacant_read {a : Plan} (h : a.ok) (e : a.side=none) :
    (a.profile.M∩a.profile.N).card=0 ∧ (a.profile.M∪a.profile.N)ᶜ=Y := by
  obtain ⟨_,_,_,k,t⟩ := h.2
  have n : a.profile.joint=false := by rw [Plan.profile,e]
  rw [ite_eq_right (show ¬ a.profile.joint=true by simp [n])] at t
  exact ⟨t,k.trans (by rewrite [Plan.profile,e]; rfl)⟩

theorem join_read {a : Plan} (h : a.ok) {r : Fin 12} (e : a.side=some r) :
    a.profile.M∩a.profile.N={0} ∧ a.profile.N=(reed r).keys := by
  obtain ⟨_,_,_,_,t⟩ := h.2
  have n : a.profile.joint=true := by rw [Plan.profile,e]
  rw [ite_eq_left n] at t
  exact ⟨t.1,by rewrite [nodes_read,Plan.nodes,e]; rfl⟩

theorem vacant_pull {x y : HalfFrame} {a c : Plan}
    (u : a.ok) (v : c.ok) (su : a.side=none) (sv : c.side=none)
    (e : back x.1 (halfMap x) a=back y.1 (halfMap y) c) :
    x=y ∧ a.profile.M=c.profile.M ∧ a.profile.N=c.profile.N := by
  obtain ⟨b,l,m⟩ := back_identical u v e
  have n : travel (halfMap x) Y=travel (halfMap y) Y := by
    calc
      _ = travel (halfMap x) (a.profile.M∪a.profile.N)ᶜ := by rw [(vacant_read u su).2]
      _ = travel (halfMap y) (c.profile.M∪c.profile.N)ᶜ := by
        rw [move_compl,move_compl,move_union,move_union,l,m]
      _ = _ := by rw [(vacant_read v sv).2]
  have s := half_inverse b n
  subst y
  exact ⟨rfl,travel_cancel _ l,travel_cancel _ m⟩

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
