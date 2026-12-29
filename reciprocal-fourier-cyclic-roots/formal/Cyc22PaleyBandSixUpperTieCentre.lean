module

import Cyc22PaleyBandSixUpperOppositePair
public import Cyc22PaleyBandSixUpperTieMean
import Mathlib.Data.Finset.Image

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

namespace Tied

/-- Linear expression using positive three times the tied parameter. -/
abbrev plusLin (u e : F) := e-3+3*u
/-- Linear expression using negative three times the tied parameter. -/
abbrev minusLin (u e : F) := e-3-3*u
/-- Quadratic tilt in the tied parameter and the common offset. -/
abbrev tilt (u e : F) := 3*u^2+2*e+2

variable {P N : Keys} {u e v w z : F}

theorem centred (h : Layer P N u e v) :
    Three (tone 1 1 P) (plusLin u e) (v-3*u+tilt u e) ∧
      Three (tone (-1) 1 N) (minusLin u e) (v-3*u-tilt u e) := by
  refine ⟨⟨(tone_size 1 one_ne_zero P).trans h.plus.size,?_⟩,
    ⟨(tone_size (-1) one_ne_zero N).trans h.minus.size,?_⟩⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    calc
      _ = x^3-3*x^2+(e+3*u)*x-(v+3*(u^2+e)) := by rw [plusLin,tilt]; ring
      _ = 0 := h.plus.root x hx
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    calc
      _ = x^3-(-3)*x^2+(e-3*u)*x-(v-3*(u^2+e)) := by rw [minusLin,tilt]; ring
      _ = 0 := h.minus.root x hx

theorem equal_first (p : Three P e w) (n : Three N e z) (h : w+z ≠ 0) :
    w = z ∧ w ≠ 0 := by
  have hw : w ≠ 0 := by
    rintro rfl
    have hz : z ≠ 0 := fun hz => h (by rw [hz,zero_add])
    exact Reduce.no_match n p hz rfl
  have hz : z ≠ 0 := by
    rintro rfl
    exact Reduce.no_match p n hw rfl
  have e₁ := (Reduce.product_relation p).resolve_left hw
  have e₂ := (Reduce.product_relation n).resolve_left hz
  have e₃ : (w-z)*(w+z) = 0 := by
    calc
      _ = w^2-z^2 := by ring
      _ = 0 := by rw [e₁,e₂,sub_self]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e₃).resolve_right h),hw⟩

theorem three_ne (p : Three P e w) : e ≠ 0 := by
  by_cases hw : w = 0
  · subst w
    obtain ⟨i,hi,_⟩ := Reduce.symmetric p
    rw [hi]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (four_ray_ne i))
  obtain ⟨l,hl,he,_⟩ := Reduce.scale p hw
  rw [he]
  exact mul_ne_zero (by decide) (pow_ne_zero 2 hl)

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
