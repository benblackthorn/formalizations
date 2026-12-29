module

public import Cyc22SquareKeelSevenFive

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

/-- At least one nonzero entry among the three coefficients. -/
@[expose] def active (x y z : ℂ) : Prop := x≠0 ∨ y≠0 ∨ z≠0

/-- Linear combination of three functions at the chosen position. -/
@[expose] def line3 {K : Type} [CommRing K] (F G H : Key → K) (x y z : K) (t : Key) :=
  x*F t+y*G t+z*H t

/-- Nontrivial three-term combination vanishing on three given positions. -/
@[expose] def silent (F G H : Key → ℂ) (a b c : Key) : Prop :=
  ∃ x y z, active x y z ∧ ∀ t∈({a,b,c} : Finset Key),line3 F G H x y z t=0

theorem silent_shift (F G H : Key → ℂ) (a b c : Key) :
    silent F G H b c a ↔ silent F G H a b c := by
  have h : ({b,c,a}:Finset Key)={a,b,c} := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm]
  unfold silent
  rw [h]

theorem leg_shift {K : Type} [CommRing K] (F G H : Key → K) (a b c : Key) :
    leg F G H b c a = leg F G H a b c := by
  unfold leg
  ring

theorem silent_pivot (F G H : Key → ℂ) (a b c : Key)
    (m : wheel F G a b ≠ 0) (r : leg F G H a b c=0) :
    silent F G H a b c := by
  refine ⟨wheel G H a b,wheel H F a b,wheel F G a b,.inr (.inr m),?_⟩
  intro t h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · unfold line3 wheel; ring
  · unfold line3 wheel; ring
  · unfold line3 wheel
    unfold leg wheel at r
    linear_combination r

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
