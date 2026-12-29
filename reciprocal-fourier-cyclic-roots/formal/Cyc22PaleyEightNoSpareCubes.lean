module

public import Cyc22PaleyEightNoSpareExtract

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

namespace FiveCut

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming undo_cube → un_cube

theorem no_triangle {a b : F} (h : a ≠ 0)
    (e : a^2 + a*b + b^2 = 0) : False := by
  have c : a^3 = b^3 := by linear_combination (a-b)*e
  have u : a = b := by rw [← un_cube a,c,un_cube]
  rw [← u] at e
  exact mul_ne_zero (by decide : (3:F) ≠ 0) (pow_ne_zero 2 h) (by linear_combination e)

theorem no_affine {x y z c d : F} (h : x ≠ y) (n : c*x+d ≠ 0)
    (e : (c*x+d) + (c*y+d) + (c*z+d) = 0)
    (f : x*(c*x+d) + y*(c*y+d) + z*(c*z+d) = 0) : False := by
  have a : c ≠ 0 := by
    intro p
    subst c
    apply n
    apply mul_left_cancel₀ (by decide : (3:F) ≠ 0)
    linear_combination e
  have m := mul_ne_zero (by decide : (2:F) ≠ 0) a
  apply no_triangle (b := y-z) (sub_ne_zero.mpr h)
  apply mul_left_cancel₀ m
  linear_combination 3*f - (x+y+z)*e

theorem weighted_ne {x y z a b c : F} (hx : x ≠ y) (hz : x ≠ z)
    (n : a ≠ 0) (e : a+b+c = 0) (f : x*a+y*b+z*c = 0) :
    x^2*a+y^2*b+z^2*c ≠ 0 := by
  intro p
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hz)) n
    (by linear_combination p - (y+z)*f + y*z*e)

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
