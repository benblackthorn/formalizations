module

public import Cyc22SquareKeelWheel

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem leg_extension (U V G K : Key → ℂ) (a b z : Key) (α β : ℂ) :
    (V a*(α*G b+β*K b)-V b*(α*G a+β*K a))*U z+
    (U b*(α*G a+β*K a)-U a*(α*G b+β*K b))*V z+
    (wheel U V a b*α)*G z+(wheel U V a b*β)*K z =
    α*leg U V G a b z+β*leg U V K a b z := by
  unfold leg wheel
  ring

theorem wheel_kernel {x y z t : ℂ} :
    x*t-z*y=0 ↔
    ∃ α β : ℂ, (α≠0 ∨ β≠0) ∧ α*x+β*y=0 ∧ α*z+β*t=0 := by
  constructor
  · intro h
    by_cases m : x=0 ∧ y=0
    · obtain ⟨rfl,rfl⟩ := m
      by_cases k : z=0 ∧ t=0
      · obtain ⟨rfl,rfl⟩ := k
        exact ⟨1,0,by simp⟩
      refine ⟨t,-z,?_,by ring,by ring⟩
      by_cases p : t=0
      · right; exact neg_ne_zero.mpr (fun a => k ⟨a,p⟩)
      · exact .inl p
    refine ⟨y,-x,?_,by ring,?_⟩
    · by_cases p : y=0
      · right; exact neg_ne_zero.mpr (fun a => m ⟨a,p⟩)
      · exact .inl p
    · linear_combination (-1)*h
  · rintro ⟨α,β,nz,f,g⟩
    rcases nz with p|p
    · have e : α*(x*t-z*y)=0 := by linear_combination t*f - y*g
      exact (mul_eq_zero.mp e).resolve_left p
    · have e : β*(x*t-z*y)=0 := by linear_combination x*g - z*f
      exact (mul_eq_zero.mp e).resolve_left p

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
