module

public import Cyc22SquareKeelVacant65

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

theorem all_twins {a : Twin} (h : a.ok) : ∃ i j,twinsAt i j=a := by
  obtain ⟨i,e⟩ := extraPair_covers a.x a.y h.1 h.2.2.2.1
  have lift (x : Key) (u : x∈a.holes.keys) : ∃ k,spare i k=x := by
    apply spare_covers
    rw [e]
    rw [←h.2.2.2.2.2] at u
    have g := Finset.mem_compl.mp u
    exact fun hx => g (Finset.mem_union.mpr (.inr hx))
  obtain ⟨p,r⟩ := lift a.holes.a (by simp [FourSet.keys])
  obtain ⟨q,s⟩ := lift a.holes.b (by simp [FourSet.keys])
  obtain ⟨w,t⟩ := lift a.holes.c (by simp [FourSet.keys])
  obtain ⟨z,u⟩ := lift a.holes.d (by simp [FourSet.keys])
  obtain ⟨ab,bc,cd⟩ := h.2.1
  obtain ⟨j,v⟩ := holesAt_covers p q w z
    (spare_order i p q (by rw [r,s]; exact ab))
    (spare_order i q w (by rw [s,t]; exact bc))
    (spare_order i w z (by rw [t,u]; exact cd))
  refine ⟨i,j,?_⟩
  unfold twinsAt
  rw [v,e]
  change Twin.mk a.x a.y ⟨spare i p,spare i q,spare i w,spare i z⟩=a
  rw [r,s,t,u]

theorem high65_cover {p : Rig} (h : p.ok) :
    (∃ i,p = .plain (Loose.quartz i)) ∨
    (∃ r i,p = .plain (Loose.crystal r i)) ∨
    (∃ r i,p = .twin (twinsAt r i)) := by
  cases p with
  | plain a =>
    rcases Loose.path (a:=a) h with ⟨i,rfl⟩|⟨r,i,rfl⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr (.inl ⟨r,i,rfl⟩)
  | twin a =>
    obtain ⟨i,j,rfl⟩ := all_twins (a:=a) h
    exact .inr (.inr ⟨i,j,rfl⟩)

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
