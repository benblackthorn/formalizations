module

public import Cyc22SquareKeelInitialLeg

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

theorem strike_of_zero (U V F G H : Key → ℂ) (Z : FiveSlots)
    (pq : wheel U V Z.i Z.j≠0) (s : signed5 U V F G H Z=0) :
    strikes U V F G H Z := by
  unfold signed5 at s
  obtain ⟨x,y,z,n,k⟩ := silent_of_leg _ _ _ _ _ _ s
  let R := line3 F G H x y z
  refine ⟨V Z.i*R Z.j-V Z.j*R Z.i,U Z.j*R Z.i-U Z.i*R Z.j,
    _,_,_,active_scale n pq,?_⟩
  intro t ht
  dsimp only [R]
  rw [unfold_corner]
  rcases Finset.mem_insert.mp ht with e|h
  · rw [e,← stripe]
    exact (test_blind _ _ _ _ _).1
  rcases Finset.mem_insert.mp h with e|h
  · rw [e,← stripe]
    exact (test_blind _ _ _ _ _).2
  exact k t h

theorem strikes_iff (U V F G H : Key → ℂ) (Z : FiveSlots)
    (pq : wheel U V Z.i Z.j≠0) :
    strikes U V F G H Z ↔ signed5 U V F G H Z=0 :=
  ⟨strike_zero _ _ _ _ _ _,strike_of_zero _ _ _ _ _ _ pq⟩

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
