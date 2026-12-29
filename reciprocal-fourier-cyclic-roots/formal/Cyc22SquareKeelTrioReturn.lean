module

public import Cyc22SquareKeelTrioCorner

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

theorem leg_of_silent (F G H : Key → ℂ) (a b c : Key)
    (h : silent F G H a b c) : leg F G H a b c=0 := by
  obtain ⟨x,y,z,n,p⟩ := h
  have u := p a (by simp)
  have v := p b (by simp)
  have w := p c (by simp)
  have cancel (t : ℂ) (nz : t≠0) (k : t*leg F G H a b c=0) : leg F G H a b c=0 :=
    (mul_eq_zero.mp k).resolve_left nz
  unfold line3 at u v w
  rcases n with e|e|e
  · apply cancel x e
    unfold leg wheel
    linear_combination (G b*H c-G c*H b)*u+(G c*H a-G a*H c)*v+(G a*H b-G b*H a)*w
  · apply cancel y e
    unfold leg wheel
    linear_combination (H b*F c-H c*F b)*u+(H c*F a-H a*F c)*v+(H a*F b-H b*F a)*w
  · apply cancel z e
    unfold leg wheel
    linear_combination (F b*G c-F c*G b)*u+(F c*G a-F a*G c)*v+(F a*G b-F b*G a)*w

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
