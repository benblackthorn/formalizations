module

public import Cyc22SquareKeelTrineKeys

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

theorem clear_ruling (q : ℂ) {R : Harbor.Trine} (h : Harbor.separates R)
    (N : Finset Key) : ruling q ∅ (row3 R) N ∅
      (burst (W q) N R.a) (burst (W q) N R.b) (burst (W q) N R.c) := by
  intro C
  constructor
  · rintro ⟨d,v,a,_,rfl⟩
    rw [active3] at a
    refine ⟨_,_,_,a.resolve_left (by simp),?_⟩
    funext t
    rw [three_charge q h,Finset.sum_empty,zero_add]
  · rintro ⟨x,y,z,a,rfl⟩
    obtain ⟨e,f,g⟩ := from_load h x y z
    refine ⟨0,loadThree R x y z,?_,by simp,?_⟩
    · rw [active3,e,f,g]
      exact Or.inr a
    funext t
    rw [three_charge q h,Finset.sum_empty,zero_add,e,f,g]

theorem shared_three (q : ℂ) {R : Harbor.Trine} (h : Harbor.separates R)
    (v : Key → ℂ) :
    (∀ t∈({0}:Finset Key),Harbor.tune (W q) (row3 R) v t=0) ↔
    v R.a+v R.b+v R.c=0 := by
  simp [Harbor.tune,W_zero,sum3 h]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
