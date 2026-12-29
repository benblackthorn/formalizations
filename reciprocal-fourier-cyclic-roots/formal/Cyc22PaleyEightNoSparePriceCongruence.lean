module

public import Cyc22PaleyEightNoSpareIntegerValue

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

/-- Congruence proved with a *mass-zero* integral difference
divided by two. This strict form suffices for determinant parity. -/
structure Coupled (q : C22ProjectiveRoot) (x y : ℂ) : Prop where
  left : ∃ n, IntegralAt q x n
  right : ∃ n, IntegralAt q y n
  gap : ∃ z, IntegralAt q z 0 ∧ x-y = 2*z

variable {q : C22ProjectiveRoot} {x y z w : ℂ} {n : ℤ}

theorem IntegralAt.identity (h : IntegralAt q x n) : Coupled q x x :=
  ⟨⟨n,h⟩,⟨n,h⟩,0,integral_zero q,by ring⟩

theorem Coupled.trans (h : Coupled q x y) (k : Coupled q y z) : Coupled q x z := by
  obtain ⟨a,ha,ea⟩ := h.gap
  obtain ⟨b,hb,eb⟩ := k.gap
  exact ⟨h.left,k.right,a+b,by simpa using ha.add hb,by linear_combination ea + eb⟩

theorem Coupled.sum (h : Coupled q x y) (k : Coupled q z w) :
    Coupled q (x+z) (y+w) := by
  obtain ⟨m,hx⟩ := h.left
  obtain ⟨n,hy⟩ := h.right
  obtain ⟨p,hz⟩ := k.left
  obtain ⟨r,hw⟩ := k.right
  obtain ⟨a,ha,ea⟩ := h.gap
  obtain ⟨b,hb,eb⟩ := k.gap
  exact ⟨⟨_,hx.add hz⟩,⟨_,hy.add hw⟩,a+b,by simpa using ha.add hb,
    by linear_combination ea + eb⟩

theorem Coupled.product (h : Coupled q x y) (k : Coupled q z w) :
    Coupled q (x*z) (y*w) := by
  obtain ⟨m,hx⟩ := h.left
  obtain ⟨n,hy⟩ := h.right
  obtain ⟨p,hz⟩ := k.left
  obtain ⟨r,hw⟩ := k.right
  obtain ⟨a,ha,ea⟩ := h.gap
  obtain ⟨b,hb,eb⟩ := k.gap
  exact ⟨⟨_,hx.mul hz⟩,⟨_,hy.mul hw⟩,a*z+y*b,
    by simpa using (ha.massLead hz).add (hy.massTrail hb),
    by linear_combination z*ea + y*eb⟩

theorem Coupled.square (h : Coupled q x y) : Coupled q (x^2) (y^2) := by
  simpa only [pow_two] using h.product h

theorem perturb (h : IntegralAt q x n) (k : IntegralAt q y 0) :
    Coupled q x (x-2*y) := by
  have he : IntegralAt q (2:ℂ) 2 := by simpa using integral_int q 2
  exact ⟨⟨_,h⟩,⟨_,h.sub (he.mul k)⟩,y,k,by ring⟩

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
