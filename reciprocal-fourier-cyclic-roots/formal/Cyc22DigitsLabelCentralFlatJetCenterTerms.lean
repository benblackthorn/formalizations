module

public import Cyc22DigitsLabelCentralFlatJetSix

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Quadratic centered expression in a sum, product and displacement. -/
abbrev squareAt (d s p : F) := 8*(s^2 - 3*p - d*s + d^2)

/-- Cubic centered expression in a sum, product and displacement. -/
abbrev cubeAt (d s p : F) :=
  5*(2*s^3 - 9*s*p + d*(-3*s^2+18*p) - 3*d^2*s + 2*d^3)

theorem square_formula (d a b : F) : sqr ![d,a,b] = squareAt d (a+b) (a*b) := by
  let x : Labels := ![d,a,b]
  have hm : 3*mean x = d+a+b := mean_read x
  have hh : 3*sqr x =
      3*(d^2+a^2+b^2)-2*(3*mean x)*(d+a+b)+(3*mean x)^2 := by
    change 3*((d-mean x)^2+(a-mean x)^2+(b-mean x)^2) = _
    ring
  rw [hm] at hh
  calc
    _ = (4*3)*sqr x := by rw [show (4 : F)*3 = 1 by decide,one_mul]
    _ = _ := by rw [mul_assoc,hh,squareAt]; ring

theorem cube_formula (d a b : F) : cub ![d,a,b] = cubeAt d (a+b) (a*b) := by
  let x : Labels := ![d,a,b]
  have hm : 3*mean x = d+a+b := mean_read x
  have hh : 9*cub x =
      9*(d^3+a^3+b^3)-9*(3*mean x)*(d^2+a^2+b^2)+3*(3*mean x)^2*(d+a+b) -
        (3*mean x)^3 := by
    change 9*((d-mean x)^3+(a-mean x)^3+(b-mean x)^3) = _
    ring
  rw [hm] at hh
  calc
    _ = (5*9)*cub x := by rw [show (5 : F)*9 = 1 by decide,one_mul]
    _ = _ := by rw [mul_assoc,hh,cubeAt]; ring

theorem drift_term {y : Labels} (hy : mean y = 0) (t : Labels) (a b : F) :
    driftPhase y t ![0,a,b] ![1,a,b] = -mean t*(1+(a+b)) := by
  rw [driftPhase,phase,phase,hy]
  have hh : 3*mean ![1,a,b] = 1+(a+b) := by rw [mean_read]; simp [total,add_assoc]
  rw [← hh]
  ring

/-- Powers here include the missing-frequency shift δ. In
particular the cubic record is not the centered-only test. -/
abbrev kZero : Six := ⟨1,0,0,0,0,0⟩
/-- First-order six-tuple with the negated shift in its first two positions. -/
abbrev kOne (δ : F) : Six := ⟨-δ,-δ,0,0,0,0⟩
/-- Second-order six-tuple combining the squared shift and moment data. -/
abbrev kTwo (δ X Y : F) : Six :=
  ⟨8*δ^2+8*Y,16*δ^2-8*Y,-24*(X+Y),8*δ^2+8*(X+Y),0,0⟩
/-- Third-order six-tuple combining the cubed shift and moment data. -/
abbrev kThree (δ X Y A B : F) : Six :=
  ⟨-40*δ^3-120*δ*Y-60*B, -120*δ^3+90*B,
    360*δ*(X+Y)-540*B, -120*δ^3-120*δ*X+90*B,
    360*δ*(X+Y)+270*(B-A), -40*δ^3-120*δ*(X+Y)+60*(A-B)⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
