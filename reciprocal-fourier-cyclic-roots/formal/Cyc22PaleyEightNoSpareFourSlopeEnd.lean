module

public import Cyc22PaleyEightNoSpareFourSlopeCubic

import Mathlib.FieldTheory.Finite.Basic

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic renaming H → cut3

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

open FiveCut

variable {b d u : F}

theorem Tail.plus (h : Tail b d u) (v : d = u^2) (hu : u^5 = 1) : u = 1 := by
  have z : (u-1)*(5*u+3) = 0 := by linear_combination h.level - 8*v
  rcases mul_eq_zero.mp z with a | a
  · exact sub_eq_zero.mp a
  have k : u = 6 := by
    apply mul_left_cancel₀ (by decide : (5:F) ≠ 0)
    linear_combination a - 3*(by decide : (11:F) = 0)
  rw [k] at hu
  exact ((show (6:F)^5 ≠ 1 by decide) hu).elim

theorem Tail.minus (h : Tail b d u) (v : d = -(u^2)) : False := by
  have k : u = 4 := by
    apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    linear_combination -h.level + 8*v - (u^2+1)*(by decide : (11:F) = 0)
  have a : b = 8 := by
    apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    linear_combination h.define_u + k - (by decide : (11:F) = 0)
  have w := h.cube
  rw [v,k,a] at w
  exact (by decide : -(8:F)^2+2*8*(-(4^2)) ≠ 4^3) w

theorem Tail.one (h : Tail b d u) (hu : u^5 = 1) :
    u = 1 ∧ b = 1 ∧ d = 1 := by
  have z : (d-u^2)*(d+u^2) = 0 := by linear_combination h.square
  rcases mul_eq_zero.mp z with a | a
  · have e := h.plus (sub_eq_zero.mp a) hu
    have i := h.define_u
    refine ⟨e,?_,by rw [sub_eq_zero.mp a,e,one_pow]⟩
    apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    linear_combination i + e
  exact (h.minus (by linear_combination a)).elim

theorem power_of_split {m : CentralFold.TripleJets.Labels} (h : center3 m = 0) (hm : Clean m)
    (f : base m = 0) : (-middle m)^5 = 1 := by
  obtain ⟨x,hx,z⟩ : ∃ x, x ∈ Sites m ∧ x ≠ 0 := by
    by_cases k : m 0 = 0
    · exact ⟨_,in_sites m 1,fun j => hm.1 (k.trans j.symm)⟩
    exact ⟨_,in_sites m 0,k⟩
  have t := (cubic_exact h x).mp hx
  rw [cut3,f] at t
  have l : -middle m = x^2 := by
    apply mul_left_cancel₀ z
    linear_combination -t
  rw [l]
  apply mul_left_cancel₀ z
  linear_combination ZMod.pow_card x

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
