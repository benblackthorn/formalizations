module

public import Cyc22PaleyBandSixUpperLaw
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

theorem quartic_of {M : Keys} (hm : M.card = 4) : ∃ m a b c, Quartic M m a b c := by
  obtain ⟨w,x,y,z,_,_,_,_,_,_,rfl⟩ := Finset.card_eq_four.mp hm
  refine ⟨w+x+y+z,w*x+w*y+w*z+x*y+x*z+y*z,-(w*x*y+w*x*z+w*y*z+x*y*z),
    w*x*y*z,?_⟩
  intro t ht
  have he : (t-w)*(t-x)*(t-y)*(t-z) = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> simp
  apply sub_eq_zero.mp
  rw [← he]
  ring

theorem quintic_of {M : Keys} (hm : M.card = 5) : ∃ m a b c d, Quintic M m a b c d := by
  obtain ⟨z,R,_,he,hr⟩ := (Finset.card_eq_succ (n := 4)).mp hm
  obtain ⟨m,a,b,c,hq⟩ := quartic_of hr
  refine ⟨m+z,a+m*z,b-a*z,c-b*z,-c*z,?_⟩
  intro t ht
  have e : (t-z)*(t^4-(m*t^3-a*t^2-b*t-c)) = 0 := by
    rw [← he,Finset.mem_insert] at ht
    rcases ht with ht|ht
    · rw [ht,sub_self,zero_mul]
    · rw [hq t ht,sub_self,mul_zero]
  apply sub_eq_zero.mp
  rw [← e]
  ring

/-- Existence of quartic parameters and tapes obeying the four-plus-two law. -/
abbrev ReadyFour (M P N : Keys) :=
  ∃ m a b c f g, Quartic M m a b c ∧ FourLaw P N m a b c f g

/-- Existence of quintic parameters and tapes obeying the five-plus-one law. -/
abbrev ReadyFive (M P N : Keys) :=
  ∃ m a b c d f g, Quintic M m a b c d ∧ FiveLaw P N m a b c d f g

theorem ready_four {M P N : Keys} (hm : M.card = 4) (h : H4 M P N) :
    ReadyFour M P N := by
  obtain ⟨m,a,b,c,r⟩ := quartic_of hm
  obtain ⟨f,g,w⟩ := six_steps hm h r
  exact ⟨m,a,b,c,f,g,r,w⟩

theorem ready_five {M P N : Keys} (hm : M.card = 5) (h : H5 M P N) :
    ReadyFive M P N := by
  obtain ⟨m,a,b,c,d,r⟩ := quintic_of hm
  obtain ⟨f,g,w⟩ := five_steps hm h r
  exact ⟨m,a,b,c,d,f,g,r,w⟩

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
