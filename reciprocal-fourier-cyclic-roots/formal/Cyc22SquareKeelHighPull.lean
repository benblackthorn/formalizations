module

public import Cyc22SquareKeelReels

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

theorem rear_inverse {a b : Rig} {x y : Reel}
    (k : a.ok) (l : b.ok) (u : highMode x=a.full) (v : highMode y=b.full)
    (e : rear65 x a=rear65 y b) :
    x=y ∧ a.M=b.M ∧ a.N=b.N := by
  have ord (p : Rig) (g : Reel) (p0 : p.ok) :
      (travel (highCode g) p.N).card<(travel (highCode g) p.M).card := by
    rw [moved_card,moved_card,(actual_sizes p0).1,(actual_sizes p0).2.1]; decide
  obtain ⟨c,m,n⟩ := bed_inverse (ord a x k) (ord b y l) e
  have z : (a.M∩a.N).card=(b.M∩b.N).card := by
    rw [←(rear_sizes x k).2.2,←(rear_sizes y l).2.2,e]
  have eq : highMode x=highMode y := by rw [u,v,mode_eq k,mode_eq l,z]
  have fr : x=y := by
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (same_axis (x:=x) (y:=y) k l u.symm v.symm z c m n)
      | inr y => cases eq
    | inr x =>
      cases y with
      | inl y => cases eq
      | inr y => exact congrArg Sum.inr (full_axis (x:=x) (y:=y) k l u.symm v.symm c m n)
  subst y
  exact ⟨rfl,travel_cancel _ m,travel_cancel _ n⟩

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
