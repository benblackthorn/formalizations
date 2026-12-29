module

public import Cyc22PaleyEightNoSpareFourMeans

import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

/-- The zero-scale test is retained until the moment obstruction
eliminates it. A chosen nonzero row scale makes the ordered first
sum exactly one. -/
structure Normal (X Y C D : Keys) : Prop extends Frame X Y C D where
  m0 : tot (missing X Y) = 0
  w0 : tot (Cᶜ) = 0
  x01 : tot X = 0 ∨ tot X = 1

variable {X Y C D : Keys}

theorem Normal.other (f : Normal X Y C D) : tot Y = -tot X := by
  have e := f.toFrame.totals
  rw [f.m0,add_zero] at e
  have k := congrArg (fun v : F => v-tot X) e
  simpa only [add_sub_cancel_left,zero_sub] using k

theorem Frame.normalize (f : Frame X Y C D) :
    ∃ k : Chart, Normal (pullKeys k.row X) (pullKeys k.row Y)
      (pullKeys k.col C) (pullKeys k.col D) := by
  let m := tot (missing X Y)/3
  let u := tot (Cᶜ)/4
  let s := tot X-4*m
  obtain ⟨a,ha,ea⟩ : ∃ a : F, a ≠ 0 ∧ (s/a = 0 ∨ s/a = 1) := by
    by_cases h : s = 0
    · exact ⟨1,one_ne_zero,Or.inl (by rw [h,zero_div])⟩
    exact ⟨s,h,Or.inr (div_self h)⟩
  let k : Chart := ⟨m,a,ha,u⟩
  refine ⟨k,f.pull k,?_,?_,?_⟩
  · rw [missing,pull_missing,row_total]
    change (tot (missing X Y)-(missing X Y).card*m)/a = 0
    rw [f.omitted,Nat.cast_ofNat,show 3*m = tot (missing X Y) from
      mul_div_cancel₀ _ (by decide : (3:F) ≠ 0),sub_self,zero_div]
  · rw [pull_compl,col_total]
    change a*(tot (Cᶜ)-(Cᶜ).card*u) = 0
    rw [f.freq,Nat.cast_ofNat,show 4*u = tot (Cᶜ) from
      mul_div_cancel₀ _ (by decide : (4:F) ≠ 0),sub_self,mul_zero]
  rw [row_total,f.x,Nat.cast_ofNat]
  exact ea

/-- In the surviving normal form these three readings determine the
entire chart before the radius is read. -/
theorem chart_recovery (k : Chart) (f : Frame X Y C D)
    (m : tot (missing (pullKeys k.row X) (pullKeys k.row Y)) = 0)
    (c : tot ((pullKeys k.col C)ᶜ) = 0)
    (x : tot (pullKeys k.row X) = 1) :
    k.m = tot (missing X Y)/3 ∧ k.a = tot X-4*k.m ∧ k.u = tot (Cᶜ)/4 := by
  rw [missing,pull_missing,row_total] at m
  change (tot (missing X Y)-(missing X Y).card*k.m)/k.a = 0 at m
  rw [f.omitted,Nat.cast_ofNat] at m
  rw [pull_compl,col_total,f.freq,Nat.cast_ofNat] at c
  rw [row_total,f.x,Nat.cast_ofNat] at x
  have s := sub_eq_zero.mp ((div_eq_zero_iff.mp m).resolve_right k.unit)
  have t := sub_eq_zero.mp ((mul_eq_zero.mp c).resolve_left k.unit)
  refine ⟨?_,?_,?_⟩
  · rw [s,mul_div_cancel_left₀ _ (by decide : (3:F) ≠ 0)]
  · exact (by rw [div_eq_iff k.unit,one_mul] at x; exact x.symm)
  rw [t,mul_div_cancel_left₀ _ (by decide : (4:F) ≠ 0)]

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
