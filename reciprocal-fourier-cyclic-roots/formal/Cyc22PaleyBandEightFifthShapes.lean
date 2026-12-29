module

public import Cyc22PaleyBandEightFifthDifferential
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

/-- Monic depressed cubic with linear coefficient and negated constant parameter. -/
@[expose] def poly3 (p b : F) : F[X] := X^3+C p*X-C b
/-- Quadratic polynomial with three prescribed coefficients. -/
@[expose] def poly2 (a y z : F) : F[X] := C a*X^2+C y*X+C z

theorem Three.polynomial (h : Three) (hs : h.total = 0) :
    marker h.sites = poly3 h.second h.product := by
  have he := congrArg (C : F →+* F[X]) hs
  simp only [Three.total,map_add,map_zero] at he
  rw [h.marker_eq]
  simp only [poly3,Three.second,Three.product,map_add,map_mul]
  linear_combination -(X:F[X])^2*he

theorem poly2_exists {Q : F[X]} (hq : Q.natDegree = 2) :
    ∃ a y z : F, a ≠ 0 ∧ Q = poly2 a y z := by
  have hn : Q ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hq
    omega
  refine ⟨Q.coeff 2,Q.coeff 1,Q.coeff 0,?_,?_⟩
  · rw [← hq]
    exact leadingCoeff_ne_zero.mpr hn
  · ext r
    simp only [poly2,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
    by_cases h₀ : r = 0
    · simp [h₀]
    by_cases h₁ : r = 1
    · simp [h₁]
    by_cases h₂ : r = 2
    · simp [h₂]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r)]
    simp [h₀,h₁,h₂]

theorem d_poly3 (p b : F) : derivative (poly3 p b) = 3*X^2+C p := by
  rw [poly3,show (X:F[X])^3 = X*X*X by ring]
  simp only [map_add,map_sub,derivative_mul,derivative_X,derivative_C]
  ring

theorem d_poly2 (a y z : F) : derivative (poly2 a y z) = 2*C a*X+C y := by
  rw [poly2,pow_two]
  simp only [map_add,derivative_mul,derivative_X,derivative_C]
  ring

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
