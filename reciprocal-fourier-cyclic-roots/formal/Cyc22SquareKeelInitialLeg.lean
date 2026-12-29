module

public import Cyc22SquareKeelFiveSlots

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

theorem strike_zero (U V F G H : Key → ℂ) (Z : FiveSlots)
    (h : strikes U V F G H Z) : signed5 U V F G H Z=0 := by
  obtain ⟨u,v,x,y,z,n,t⟩ := h
  unfold signed5
  apply leg_of_silent
  refine ⟨x,y,z,n,?_⟩
  intro r hr
  rw [← stripe]
  have member : r∈Z.keys :=
    Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr (.inr hr)))
  exact waive _ _ _ _ _ _ u v (t _ (by simp [FiveSlots.keys]))
    (t _ (by simp [FiveSlots.keys])) (t r member)

theorem active_scale {x y z w : ℂ} (n : active x y z) (hw : w≠0) :
    active (w*x) (w*y) (w*z) := by
  rcases n with p|p|p
  · exact .inl (mul_ne_zero hw p)
  · exact .inr (.inl (mul_ne_zero hw p))
  · exact .inr (.inr (mul_ne_zero hw p))

theorem unfold_corner (U V F G H : Key → ℂ) (a b t : Key) (x y z : ℂ) :
    (V a*line3 F G H x y z b-V b*line3 F G H x y z a)*U t+
    (U b*line3 F G H x y z a-U a*line3 F G H x y z b)*V t+
    line3 F G H (wheel U V a b*x) (wheel U V a b*y) (wheel U V a b*z) t =
      line3 (leg U V F a b) (leg U V G a b) (leg U V H a b) x y z t := by
  rw [← stripe]
  unfold leg wheel line3
  ring

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
