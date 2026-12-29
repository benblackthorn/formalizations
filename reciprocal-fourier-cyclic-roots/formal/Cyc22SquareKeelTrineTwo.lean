module

public import Cyc22SquareKeelTwoNodes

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

theorem double_ruling {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {R : Harbor.Trine} (h : Harbor.separates R)
    (N : Finset Key) {w t : Key} (wt : w≠t) :
    ruling q {w,t} (row3 R) N Pair.Y
      (another q w) (another q t) (chordColumn (W q) N R) := by
  intro C
  constructor
  · rintro ⟨d,v,a,p,rfl⟩
    obtain ⟨z,f,g,k⟩ := (meet_pair hq h v).mp p
    refine ⟨d w,d t,z,?_,?_⟩
    · rw [active3] at a
      rcases a with ⟨i,hi,n⟩|b
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl
        · exact Or.inl n
        · exact Or.inr (Or.inl n)
      · refine Or.inr (Or.inr ?_)
        intro e
        simp [active,f,g,k,e] at b
    · funext i
      rw [three_charge q h,at_two q d wt,f,g,k]
      unfold chordColumn line3
      ring
  · rintro ⟨x,y,z,a,rfl⟩
    let v := loadThree R (z*chord (W q) R.b R.c)
      (z*chord (W q) R.c R.a) (z*chord (W q) R.a R.b)
    have val : v R.a=z*chord (W q) R.b R.c ∧ v R.b=z*chord (W q) R.c R.a ∧
        v R.c=z*chord (W q) R.a R.b := from_load h _ _ _
    let d := loadTwo w t x y 0
    have dx : d w=x := by simp [d,loadTwo]
    have dy : d t=y := by simp [d,loadTwo,Ne.symm wt]
    refine ⟨d,v,?_,(meet_pair hq h v).mpr ⟨z,val⟩,?_⟩
    · rw [active3]
      rcases a with n|n|n
      · exact Or.inl ⟨w,by simp,by rwa [dx]⟩
      · exact Or.inl ⟨t,by simp,by rwa [dy]⟩
      · refine Or.inr (Or.inr (Or.inr ?_))
        rw [val.2.2]
        exact mul_ne_zero n (chord_live hq h.1)
    · funext i
      rw [three_charge q h,at_two q d wt,dx,dy,val.1,val.2.1,val.2.2]
      unfold chordColumn line3
      ring

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
