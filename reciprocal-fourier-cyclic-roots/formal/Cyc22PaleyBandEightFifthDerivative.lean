module

public import Cyc22PaleyBandEightFifthDeck
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

theorem d_field : derivative fieldPoly = -1 := by
  rw [fieldPoly, map_sub, derivative_X_pow, derivative_X,
    show ((11 : ℕ) : F) = 0 by decide, map_zero, zero_mul, zero_sub]

theorem Three.marker_eq (t : Three) :
    marker t.sites = (X-C t.a)*(X-C t.b)*(X-C t.c) := by
  rw [marker,Three.sites,
    Finset.prod_insert (by simp [t.ab,t.ac] : t.a ∉ ({t.b,t.c} : Keys)),
    Finset.prod_insert (by simp [t.bc] : t.b ∉ ({t.c} : Keys)),
    Finset.prod_singleton,mul_assoc]

theorem Three.at_marker (t : Three) (x : F) :
    (marker t.sites).eval x = cubic t.total t.second t.product x := by
  rw [t.marker_eq,t.factor]
  simp only [eval_mul,eval_sub,eval_X,eval_C]

theorem Three.d_marker (t : Three) (x : F) :
    (derivative (marker t.sites)).eval x =
      3*x^2 - 2*t.total*x + t.second := by
  rw [t.marker_eq]
  simp only [derivative_mul,map_sub,derivative_C,derivative_X,
    eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_zero,eval_one,
    Three.total,Three.second]
  ring

theorem weighted_derivative {h n : Three} (h₀ : flux h n 0 = 0) (h₁ : flux h n 1 = 0)
    {x : F} (hx : x ∈ n.sites) :
    pulse h x * (derivative (marker n.sites)).eval x = flux h n 2 := by
  rw [n.d_marker,Three.total,Three.second]
  simp only [flux,n.sum] at h₀ h₁ ⊢
  rcases n.mem.mp hx with rfl|rfl|rfl
  · linear_combination n.b*n.c*h₀ - (n.b+n.c)*h₁
  · linear_combination n.a*n.c*h₀ - (n.a+n.c)*h₁
  · linear_combination n.a*n.b*h₀ - (n.a+n.b)*h₁

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
