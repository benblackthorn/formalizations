module

public import Cyc22SquareTideSigned

import Mathlib.Data.Fintype.Card

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem singleton_fold (q : ℂ) (N : Finset Key) {a b : Key} :
    Basin.folded q {a,b} {0} {0} N ∅ ↔
      burst (W q) N 0 a=burst (W q) N 0 b := by
  constructor
  · rintro ⟨d,v,t,_,k⟩
    have test (z : Key) (u : z∈({a,b}:Finset Key)) :
        d 0+v 0*burst (W q) N 0 z=0 := by
      simpa [W_zero] using k z u
    have l := test a (by simp)
    have r := test b (by simp)
    have nz : v 0≠0 := by
      intro h
      have e : d 0=0 := by simpa [h] using l
      rcases t with ⟨x,hx,n⟩|⟨x,hx,n⟩
      · exact n ((congrArg d (Finset.mem_singleton.mp hx)).trans e)
      · exact n ((congrArg v (Finset.mem_singleton.mp hx)).trans h)
    exact mul_left_cancel₀ nz (add_left_cancel (l.trans r.symm))
  · intro e
    refine ⟨fun _ => -burst (W q) N 0 a,fun _ => 1,
      Or.inr ⟨0,by simp,one_ne_zero⟩,by simp,?_⟩
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [W_zero,e]

/-- Keys outside the selected set and the origin. -/
@[expose] def occupied (N : Finset Key) := (insert (0:Key) N)ᶜ

theorem occupied_read {N : Finset Key} (n : 0∉N) :
    (occupied N ∪ N)ᶜ={0} ∧ occupied N ∩ N=∅ := by
  constructor
  · ext i
    by_cases t : i=0
    · subst i
      simp [occupied,n]
    · by_cases u : i∈N <;> simp [occupied,t,u]
  · ext i
    simp [occupied]

theorem singleton_signed {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {a b : Key} (d : a≠b) {N : Finset Key} (n : 0∉N) :
    (block q (bed false ({a,b}:Finset Key)ᶜ {0}) (bed false (occupied N) N)).rank<10 ↔
    burst (W q) N 0 a=burst (W q) N 0 b := by
  have k : ({a,b}:Finset Key).card=2 := by simp [d]
  have size : (({a,b}:Finset Key)ᶜ).card+({0}:Finset Key).card=10 := by
    rw [Finset.card_singleton,Finset.card_compl,show Fintype.card Key=11 by decide,k]
  rw [common_fold hq size,compl_compl,(occupied_read n).1,(occupied_read n).2]
  exact singleton_fold q N

end Tide
end Regular
end Grading
end Cyc22.Rect
