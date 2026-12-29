module

public import Cyc22SquareKeelHighLabel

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

/-- Use the common keys of M and N, or the keys outside both sets if they are disjoint. -/
@[expose] def pinAxis (p : Rig) : Finset Key :=
  if (p.M∩p.N).card=0 then (p.M∪p.N)ᶜ else p.M∩p.N

theorem halfAxis {p : Rig} (h : p.ok) (s : p.full=false) :
    pinAxis p=Pair.Y ∧ (p.M∩p.N).card≠1 := by
  cases p with
  | plain a =>
    change a.ok at h
    have n : a.side=none := by
      cases k : a.side with
      | none => rfl
      | some r => simp [Rig.full,k] at s
    obtain ⟨z,u⟩ := Loose.vacant_read h n
    change (if (a.profile.M∩a.profile.N).card=0 then (a.profile.M∪a.profile.N)ᶜ
      else a.profile.M∩a.profile.N)=Pair.Y ∧ (a.profile.M∩a.profile.N).card≠1
    rw [z,ite_eq_left rfl,u]; simp
  | twin a =>
    change a.ok at h
    change (if (a.M∩a.N).card=0 then (a.M∪a.N)ᶜ else a.M∩a.N)=Pair.Y ∧
      (a.M∩a.N).card≠1
    rw [h.2.2.2.2.1,show Pair.Y.card=2 by decide,ite_eq_right (by decide)]; simp

theorem fullAxis {p : Rig} (h : p.ok) (s : p.full=true) :
    p.M∩p.N={0} ∧ ∃ i,p.N=(Loose.reed i).keys := by
  cases p with
  | plain a =>
    change a.ok at h
    cases k : a.side with
    | none => simp [Rig.full,k] at s
    | some r =>
      obtain ⟨v,n⟩ := Loose.join_read h k
      exact ⟨v,r,n⟩
  | twin a => simp [Rig.full] at s

theorem mode_eq {p : Rig} (h : p.ok) : p.full=decide ((p.M∩p.N).card=1) := by
  cases s : p.full with
  | false => simp [(halfAxis h s).2]
  | true => simp [(fullAxis h s).1]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
