module

public import Cyc22PaleyBandEightFifthShapes
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial

theorem compare_poly (p b a y z : F) :
    derivative (poly3 p b) * poly2 a y z -
      poly3 p b * derivative (poly2 a y z) - (poly2 a y z)^2 =
      C (a-a^2)*X^4 + C (2*y-2*a*y)*X^3 +
      C (3*z-a*p-y^2-2*a*z)*X^2 + C (2*a*b-2*y*z)*X + C (p*z+b*y-z^2) := by
  rw [d_poly3,d_poly2]
  simp only [poly3,poly2,map_mul,map_add,map_sub,map_pow,map_ofNat]
  ring

theorem divide_poly {p b a y z : F} (ha : a ≠ 0)
    (hu : derivative (poly3 p b) * poly2 a y z -
      poly3 p b * derivative (poly2 a y z) - (poly2 a y z)^2 = 0) :
    poly3 p b = (X-C y)*poly2 a y z := by
  rw [compare_poly] at hu
  have h₄ : a-a^2 = 0 := by
    simpa +decide only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero,
      ite_true,ite_false,mul_zero,mul_one,add_zero,zero_add] using
      congrArg (fun W : F[X] => W.coeff 4) hu
  have h₂ : 3*z-a*p-y^2-2*a*z = 0 := by
    simpa +decide only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero,
      ite_true,ite_false,mul_zero,mul_one,add_zero,zero_add] using
      congrArg (fun W : F[X] => W.coeff 2) hu
  have h₁ : 2*a*b-2*y*z = 0 := by
    simpa +decide only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero,
      ite_true,ite_false,mul_zero,mul_one,add_zero,zero_add] using
      congrArg (fun W : F[X] => W.coeff 1) hu
  have ea : a = 1 := by
    apply mul_left_cancel₀ ha
    linear_combination -h₄
  subst a
  have eb : b = y*z := by
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
    linear_combination h₁
  have ep : p = z-y^2 := by linear_combination -h₂
  rw [eb,ep]
  simp only [poly3,poly2,map_one,map_mul,map_pow,map_sub]
  ring

theorem Signs.factor {G : F[X]} {h n : Three} (s : Signs h n G)
    (hs : h.total = 0) :
    ∃ y ∈ h.sites, (G^2-1)*(X-C y) = fieldPoly := by
  obtain ⟨Q,hq,hD⟩ := s.quotient
  have hd := differential s.degree ((marker_card _).trans h.card) hq hD
  obtain ⟨a,y,z,ha,he⟩ := poly2_exists hq
  have hv : marker h.sites = (X-C y)*Q := by
    rw [h.polynomial hs,he] at hd ⊢
    exact divide_poly ha hd
  have hn : Q ≠ 0 := by
    intro hQ
    rw [hQ,natDegree_zero] at hq
    omega
  refine ⟨y,(marker_at _ _).mp ?_,?_⟩
  · rw [hv,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]
  · apply mul_right_cancel₀ hn
    rw [mul_assoc,← hv,hD]

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
