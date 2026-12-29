module

public import Cyc22BandEight64NoHoleEqualMeanField
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

/-- Elementary coefficients of the monic quartet product, including
the sign on the linear coefficient. These depend only on the set. -/
@[expose] def quadraticRead (S : Finset F₁₁) : F₁₁ :=
  6 * ((∑ x ∈ S,x)^2 - ∑ x ∈ S,x^2)

/-- Cubic expression in the power sums of the residue set. -/
@[expose] def linearRead (S : Finset F₁₁) : F₁₁ :=
  2 * (-(∑ x ∈ S,x)^3 + 3*(∑ x ∈ S,x)*(∑ x ∈ S,x^2) - 2*(∑ x ∈ S,x^3))

theorem read_quartet (S : Finset F₁₁) (hc : S.card = 4) :
    (∏ x ∈ S, (X - C x)) =
      X^4 - C (∑ x ∈ S,x)*X^3 + C (quadraticRead S)*X^2 +
        C (linearRead S)*X + C (∏ x ∈ S,x) := by
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := Finset.card_eq_four.mp hc
  have ne₁ : x ∉ ({y,z,w} : Finset F₁₁) := by simp [hxy,hxz,hxw]
  have ne₂ : y ∉ ({z,w} : Finset F₁₁) := by simp [hyz,hyw]
  have q : quadraticRead {x,y,z,w} = x*y+x*z+x*w+y*z+y*w+z*w := by
    unfold quadraticRead
    simp only [Finset.sum_insert ne₁,Finset.sum_insert ne₂,Finset.sum_pair hzw]
    have eq : (x+(y+(z+w)))^2 - (x^2+(y^2+(z^2+w^2))) =
        2*(x*y+x*z+x*w+y*z+y*w+z*w) := by ring
    rw [eq,← mul_assoc,show (6 : F₁₁)*2 = 1 by decide,one_mul]
  have l : linearRead {x,y,z,w} = -(x*y*z+x*y*w+x*z*w+y*z*w) := by
    unfold linearRead
    simp only [Finset.sum_insert ne₁,Finset.sum_insert ne₂,Finset.sum_pair hzw]
    have eq : -(x+(y+(z+w)))^3 + 3*(x+(y+(z+w)))*(x^2+(y^2+(z^2+w^2))) -
        2*(x^3+(y^3+(z^3+w^3))) = 6*(-(x*y*z+x*y*w+x*z*w+y*z*w)) := by ring
    rw [eq,← mul_assoc,show (2 : F₁₁)*6 = 1 by decide,one_mul]
  rw [q,l]
  simp only [Finset.prod_insert ne₁,Finset.prod_insert ne₂,Finset.prod_pair hzw,
    Finset.sum_insert ne₁,Finset.sum_insert ne₂,Finset.sum_pair hzw,
    map_add,map_mul,map_neg]
  ring

/-- Degree two of the difference after cancelling degrees five through
three in the gauge sum(P)=0, sum(N)=1. -/
@[expose] def pencilBarrier (P N : Finset F₁₁) : F₁₁ :=
  linearRead P - linearRead N - quadraticRead P - (quadraticRead P-quadraticRead N)^2

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
