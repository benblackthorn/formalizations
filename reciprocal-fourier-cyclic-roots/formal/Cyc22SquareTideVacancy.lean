module

public import Cyc22SquareTideSingletonView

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

theorem recover_colOne {M N : Finset Key}
    (u : (M∪N)ᶜ={0}) (v : M∩N=∅) :
    0∉N ∧ M=occupied N := by
  have k : 0∉M∪N := Finset.mem_compl.mp (by rw [u]; simp)
  refine ⟨fun h => k (Finset.mem_union.mpr (Or.inr h)),?_⟩
  ext i
  by_cases z : i=0
  · subst i
    have b : 0∉M := fun h => k (Finset.mem_union.mpr (Or.inl h))
    simp [occupied,b]
  by_cases e : i∈N
  · have r : i∉M := by
      intro d
      have f : i∈M∩N := Finset.mem_inter.mpr ⟨d,e⟩
      rw [v] at f
      exact Finset.notMem_empty i f
    simp [occupied,e,r]
  · have r : i∈M := by
      by_contra t
      have f : i∈(M∪N)ᶜ := by simp [t,e]
      rw [u,Finset.mem_singleton] at f
      exact z f
    simp [occupied,z,e,r]

theorem colOne_preimage {f : Bool} {M N : Finset Key} {s : ℕ}
    (k : Slice f M N s) (v : (M∩N).card<1) :
    ∃ (h : Key) (B : Finset Key),B.card=s ∧ 0∉B ∧ colOne f h B=bed f M N := by
  obtain ⟨x,y,_,_⟩ := k
  have noj : (M∩N).card=0 := Nat.le_antisymm (Nat.le_of_lt_succ v) (Nat.zero_le _)
  have a := Finset.card_union_add_card_inter M N
  rw [noj,Nat.add_zero,y] at a
  have ten : (M∪N).card=10 := a.trans x
  have gap : ((M∪N)ᶜ).card=1 := by
    rw [Finset.card_compl,show Fintype.card Key=11 by decide,ten]
  obtain ⟨h,e⟩ := Finset.card_eq_one.mp gap
  obtain ⟨A,m⟩ := back_image (slide h) M
  obtain ⟨B,n⟩ := back_image (slide h) N
  have u : (A∪B)ᶜ={0} := by
    apply travel_cancel (slide h)
    rw [move_compl,move_union,m,n,e,slide_zero]
  have d : A∩B=∅ := by
    apply Finset.card_eq_zero.mp
    rw [←moved_card (slide h) (A∩B),move_meet,m,n]
    exact noj
  obtain ⟨z,o⟩ := recover_colOne u d
  exact ⟨h,B,by rw [←moved_card (slide h) B,n,y],z,
    by rw [colOne,←o,m,n]⟩

end Tide
end Regular
end Grading
end Cyc22.Rect
