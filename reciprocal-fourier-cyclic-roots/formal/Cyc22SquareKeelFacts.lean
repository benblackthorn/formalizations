module

public import Cyc22SquareKeelCommonPull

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

open Cyc22.Eleven.Fixture.Transport hiding Code

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem head_size {a : Head} (h : a.ok) :
    a.profile.M.card=6 ∧ a.profile.N.card=3 ∧ (a.profile.M∩a.profile.N).card≤1 := by
  obtain ⟨m,n,_,_,v⟩ := h.2
  refine ⟨m,by omega,?_⟩
  split at v
  · rw [v.1,Finset.card_singleton]
  · omega

theorem front_size (x : HalfFrame) {Z : FourSet} (h : ascending Z) :
    (front x Z).card=9 ∧ high (front x Z)=7 ∧ low (front x Z)=2 := by
  obtain ⟨z,_⟩ := asc_keys h
  have u : Y.card=2 := by decide +kernel
  have v : ((Z.keys)ᶜ).card=7 := by have eq := eleven_keys Z.keys; omega
  have card : (front x Z).card=9 := by
    rw [front,bed_size,moved_card,moved_card,u,v]
  have long : high (front x Z)=7 := by
    rw [front,(bed_view _ _ _).1,moved_card,moved_card,u,v]; decide +kernel
  have s := (figures (front x Z)).1
  exact ⟨card,long,by omega⟩

theorem rear_size (b : Bool) (g : Code) {a : Head} (h : a.ok) :
    (rear b g a).card=9 ∧ high (rear b g a)=6 ∧ shared (rear b g a)≤1 := by
  obtain ⟨m,n,v⟩ := head_size h
  unfold rear
  rw [bed_size,(bed_view _ _ _).1,(bed_view _ _ _).2,←move_meet]
  simpa only [moved_card,m,n] using (show 6+3=9 ∧ max 6 3=6 ∧
    (a.profile.M∩a.profile.N).card≤1 from ⟨rfl,rfl,v⟩)

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
