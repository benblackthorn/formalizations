module

public import Cyc22SquareKeelTrineOpen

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

theorem single_ruling (q : ℂ) {R : Harbor.Trine} (h : Harbor.separates R)
    (N : Finset Key) (w : Key) :
    ruling q {w} (row3 R) N {0}
      (fun t => burst (W q) N R.a t-burst (W q) N R.c t)
      (fun t => burst (W q) N R.b t-burst (W q) N R.c t)
      (another q w) := by
  intro C
  constructor
  · rintro ⟨d,v,a,s,rfl⟩
    rw [shared_three q h] at s
    have r : v R.c= -v R.a-v R.b := by linear_combination s
    refine ⟨v R.a,v R.b,d w,?_,?_⟩
    · rw [active3] at a
      rcases a with ⟨t,p,n⟩|n|n|n
      · rw [Finset.mem_singleton.mp p] at n
        exact Or.inr (Or.inr n)
      · exact Or.inl n
      · exact Or.inr (Or.inl n)
      by_cases k : v R.a=0
      · exact Or.inr (Or.inl (fun g => n (by simp [r,k,g])))
      · exact Or.inl k
    · funext t
      rw [three_charge q h,Finset.sum_singleton,r]
      unfold line3 another
      ring
  · rintro ⟨x,y,z,a,rfl⟩
    obtain ⟨e,f,g⟩ := from_load h x y (-x-y)
    refine ⟨fun _ => z,loadThree R x y (-x-y),?_,?_,?_⟩
    · rw [active3,e,f,g]
      rcases a with n|n|n
      · exact Or.inr (Or.inl n)
      · exact Or.inr (Or.inr (Or.inl n))
      · exact Or.inl ⟨w,by simp,n⟩
    · rw [shared_three q h,e,f,g]
      ring
    · funext t
      rw [three_charge q h,Finset.sum_singleton,e,f,g]
      unfold line3 another
      ring

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
