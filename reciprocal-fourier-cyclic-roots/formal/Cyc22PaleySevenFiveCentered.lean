module

public import Cyc22PaleySevenFiveContact

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- Two centered monic quartics with common square coefficient.
The labels P and N still distinguish the physical column layers. -/
structure Centered (P N : Keys) (z a b c d e : F) : Prop where
  plus : ∀ x, x+z ∈ P → x^4+a*x^2+b*x+c = 0
  minus : ∀ x, x+z ∈ N → x^4+a*x^2+d*x+e = 0

variable {P N : Keys}

theorem centered (h : Contact P N) : ∃ z a b c d e, Centered P N z a b c d e := by
  let z := -h.A.coeff 3 / (4*h.A.coeff 4)
  let u := (h.A.coeff 4)⁻¹
  have hz : h.A.coeff 3 + 4*h.A.coeff 4*z = 0 := by
    dsimp only [z]
    rw [mul_div_cancel₀ _ (mul_ne_zero (by decide : (4:F) ≠ 0) h.top),add_neg_cancel]
  have hu : u*h.A.coeff 4 = 1 := inv_mul_cancel₀ h.top
  let a := u*(h.A.coeff 2+3*h.A.coeff 3*z+6*h.A.coeff 4*z^2)
  let r := h.A.coeff 1+2*h.A.coeff 2*z+3*h.A.coeff 3*z^2+4*h.A.coeff 4*z^3
  refine ⟨z,a,u*(r+h.B.coeff 1),u*(h.A.eval z+h.B.eval z),
    u*(r-h.B.coeff 1),u*(h.A.eval z-h.B.eval z),?_,?_⟩
  · intro x hx
    calc
      _ = u*(h.A.eval (x+z)+h.B.eval (x+z)) -
          u*x^3*(h.A.coeff 3 + 4*h.A.coeff 4*z) + (1-u*h.A.coeff 4)*x^4 := by
        simp only [a,r,h.readA,h.readB]
        ring
      _ = 0 := by rw [h.plus _ hx,hz,hu]; ring
  intro x hx
  calc
    _ = u*(h.A.eval (x+z)-h.B.eval (x+z)) -
        u*x^3*(h.A.coeff 3 + 4*h.A.coeff 4*z) + (1-u*h.A.coeff 4)*x^4 := by
      simp only [a,r,h.readA,h.readB]
      ring
    _ = 0 := by rw [h.minus _ hx,hz,hu]; ring

theorem full_product (hp : P.card = 4) (hn : N.card = 4) (hd : Disjoint P N)
    {z a b c d e : F} (h : Centered P N z a b c d e) :
    ∃ w u v : F, ∀ x : F, (x^4+a*x^2+b*x+c) * (x^4+a*x^2+d*x+e) *
      (x^3+w*x^2+u*x+v) = 0 := by
  have hc : ((P ∪ N)ᶜ).card = 3 := by
    rw [Finset.card_compl,ZMod.card,Finset.card_union_of_disjoint hd,hp,hn]
  obtain ⟨i,j,k,_,_,_,hs⟩ := Finset.card_eq_three.mp hc
  let r := i-z
  let s := j-z
  let t := k-z
  refine ⟨-(r+s+t),r*s+r*t+s*t,-r*s*t,?_⟩
  intro x
  by_cases he : x+z ∈ P
  · rw [h.plus x he,zero_mul,zero_mul]
  by_cases ho : x+z ∈ N
  · rw [h.minus x ho,mul_zero,zero_mul]
  have hm : x+z ∈ (P ∪ N)ᶜ :=
    Finset.mem_compl.mpr fun hu => (Finset.mem_union.mp hu).elim he ho
  rw [hs,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hm
  rw [show x^3 + -(r+s+t)*x^2 + (r*s+r*t+s*t)*x + -r*s*t =
       (x-r)*(x-s)*(x-t) by ring]
  rcases hm with he' | he' | he'
  · rw [show x = r from eq_sub_of_add_eq he',sub_self,zero_mul,zero_mul,mul_zero]
  · rw [show x = s from eq_sub_of_add_eq he',sub_self,mul_zero,zero_mul,mul_zero]
  rw [show x = t from eq_sub_of_add_eq he',sub_self,mul_zero,mul_zero]

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
