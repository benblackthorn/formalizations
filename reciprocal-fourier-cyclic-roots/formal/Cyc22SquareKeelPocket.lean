module

public import Cyc22SquareKeelTop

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

/-- Rear support obtained by transforming both sets of a plan profile. -/
@[expose] def back (b : Bool) (g : Code) (a : Plan) : Shore :=
  bed b (travel g a.profile.M) (travel g a.profile.N)

theorem plan_size {a : Plan} (h : a.ok) :
    a.profile.M.card=5 ∧ a.profile.N.card=4 ∧ (a.profile.M∩a.profile.N).card≤1 := by
  obtain ⟨m,n,_,_,v⟩ := h.2
  refine ⟨m,by omega,?_⟩
  split at v
  · rw [v.1,Finset.card_singleton]
  · omega

theorem back_size (b : Bool) (g : Code) {a : Plan} (h : a.ok) :
    (back b g a).card=9 ∧ high (back b g a)=5 ∧ shared (back b g a)≤1 := by
  obtain ⟨m,n,v⟩ := plan_size h
  unfold back
  rw [bed_size,(bed_view _ _ _).1,(bed_view _ _ _).2,←move_meet]
  simpa only [moved_card,m,n] using (show 5+4=9 ∧ max 5 4=5 ∧
    (a.profile.M∩a.profile.N).card≤1 from ⟨rfl,rfl,v⟩)

theorem back_identical {a c : Plan} {b d : Bool} {g h : Code}
    (u : a.ok) (v : c.ok) (e : back b g a=back d h c) :
    b=d ∧ travel g a.profile.M=travel h c.profile.M ∧
      travel g a.profile.N=travel h c.profile.N := by
  have r (A : Plan) (k : A.ok) (s : Code) :
      (travel s A.profile.N).card<(travel s A.profile.M).card := by
    rw [moved_card,moved_card,(plan_size k).1,(plan_size k).2.1]; decide
  exact bed_inverse (r a u g) (r c v h) e

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
