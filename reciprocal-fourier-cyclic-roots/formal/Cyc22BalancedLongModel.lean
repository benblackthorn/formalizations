module

import Cyc22SixColumnHigh
public import Cyc22BalancedMissing
public import Cyc22BalancedComparison
import Mathlib.FieldTheory.Finite.Basic

/-!
# The sixth price polynomial and its complement, without assuming either frequency set
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Monic, with the quartic coefficient written as 5p. -/
structure Long where
  /-- Parameter giving one fifth of the quartic coefficient of the monic sextic. -/
  p : F
  /-- Cubic coefficient of the centered long polynomial. -/
  a : F
  /-- Quadratic coefficient of the centered long polynomial. -/
  b : F
  /-- Linear coefficient of the centered long polynomial. -/
  c : F
  /-- Constant coefficient of the centered long polynomial. -/
  f : F

/-- Monic sextic with no fifth-degree term for the long column set. -/
@[expose] def Long.val (L : Long) (x : F) : F :=
  x^6 + 5*L.p*x^4 + L.a*x^3 + L.b*x^2 + L.c*x + L.f

/-- Model coefficients assembled from scaled moments of the cyclic table. -/
@[expose] noncomputable def model (h : Tab) : Long :=
  ⟨6*H h 4 2,10*H h 3 3,8*H h 2 4,5*H h 1 5,5*H h 0 6⟩

theorem H42 (h : Tab) : H h 4 2 = 2*(model h).p := by
  change _ = 2*(6*H h 4 2)
  rw [← mul_assoc,show (2:F)*6 = 1 by decide,one_mul]

theorem H33 (h : Tab) : H h 3 3 = 10*(model h).a := by
  change _ = 10*(10*H h 3 3)
  rw [← mul_assoc,show (10:F)*10 = 1 by decide,one_mul]

theorem H24 (h : Tab) : H h 2 4 = 7*(model h).b := by
  change _ = 7*(8*H h 2 4)
  rw [← mul_assoc,show (7:F)*8 = 1 by decide,one_mul]

variable {P : Panel} {h : Tab}

/-- The normalization multiplier here is exactly 6! = 5 modulo eleven. -/
theorem model_root (s : Lift P.cut h) (x : F) (hx : x ∈ P.C) :
    (model h).val x = 0 := by
  have e := Ulow s (by decide : 6 < 10) x hx
  rw [poly_6] at e
  change fi 0 * H h 0 6 + x*(fi 1*H h 1 5) + x^2*(fi 2*H h 2 4) +
    x^3*(fi 3*H h 3 3) + x^4*(fi 4*H h 4 2) + x^5*(fi 5*H h 5 1) +
    x^6*(fi 6*H h 6 0) = 0 at e
  have f0 : fi 0 = 1 := by simp [fi]
  rw [f0,fi_1,fi_2,fi_3,fi_4,fifth_missing s,fi_6,H6 s] at e
  calc
    _ = 5*(1*H h 0 6 + x*(1*H h 1 5) + x^2*(6*H h 2 4) + x^3*(2*H h 3 3) +
        x^4*(6*H h 4 2) + x^5*(fi 5*0) + x^6*(9*1)) -
        11*(2*x^2*H h 2 4 + 4*x^6) := by simp only [Long.val,model]; ring
    _ = 0 := by rw [e,eleven]; ring

/-- Cancel the high powers of x^11-x, then recover just the positive-degree
coefficient needed at order ten. No product over an unobserved complement. -/
theorem model_constant (s : Lift P.cut h) :
    (model h).f = 10*(model h).p*(model h).b+(model h).a^2-125*(model h).p^3 := by
  let L := model h
  let y := 25*L.p^2-L.b
  let z := 10*L.p*L.a-L.c
  have e : L.f-(10*L.p*L.b+L.a^2-125*L.p^3) = 0 := by
    refine (six_small P (L.f*z) (1+L.c*z+L.f*y) (L.b*z+L.c*y-L.f*L.a)
      (L.a*z+L.b*y-L.c*L.a-5*L.p*L.f)
      (5*L.p*z+L.a*y-L.a*L.b-5*L.p*L.c) _ ?_).1
    intro x hx
    have he : L.val x = 0 := model_root s x hx
    have hf : x^11 = x := by simpa only [ZMod.card] using FiniteField.pow_card x
    calc
      _ = L.val x*(x^5-5*L.p*x^3-L.a*x^2+y*x+z) - x^11 + x := by
        unfold Long.val y z
        ring
      _ = 0 := by rw [he,hf]; ring
  exact sub_eq_zero.mp e

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
