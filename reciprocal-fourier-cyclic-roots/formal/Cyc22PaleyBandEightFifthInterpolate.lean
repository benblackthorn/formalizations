module

public import Cyc22PaleyBandEightFifthDerivative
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

/-- The sign interpolant is on all eight original selected keys:
+1 on the five majority sites and -1 on the actual three minus sites. -/
structure Signs (h n : Three) (G : F[X]) : Prop where
  degree : G.natDegree = 5
  plus : ∀ x ∈ large h n, G.eval x = 1
  minus : ∀ x ∈ n.sites, G.eval x = -1

variable {h n : Three}

theorem quotient_at (hs : h.total = 0) (h₀ : flux h n 0 = 0) (h₁ : flux h n 1 = 0)
    {u : F} (hu : fieldPoly =
      C u * marker h.sites * marker n.sites * marker (large h n))
    {x : F} (hx : x ∈ n.sites) :
    (u * flux h n 2) * (marker (large h n)).eval x = -1 := by
  have he := congrArg (fun D : F[X] => (derivative D).eval x) hu
  change (derivative fieldPoly).eval x = _ at he
  rw [d_field] at he
  have hp : (marker h.sites).eval x = pulse h x := by rw [h.at_marker,hs,pulse]
  simp only [derivative_mul,eval_add,eval_mul,eval_neg,eval_one,eval_C,
    (marker_at _ _).mpr hx,hp,mul_zero,zero_mul,zero_add,add_zero] at he
  rw [← weighted_derivative h₀ h₁ hx]
  linear_combination -he

theorem interpolate_signs (hs : h.total = 0) (hd : Disjoint h.sites n.sites)
    (h₀ : flux h n 0 = 0) (h₁ : flux h n 1 = 0) :
    ∃ G : F[X], Signs h n G := by
  obtain ⟨u,hu,hD⟩ := deck hd
  let a := 2*(u*flux h n 2)
  have ha : a ≠ 0 := mul_ne_zero (by decide)
    (mul_ne_zero hu (vandermonde hs hd h₀ h₁))
  let V := C a * marker (large h n)
  have hv : V.natDegree = 5 := by
    rw [show V = C a * marker (large h n) from rfl,
      natDegree_mul (C_ne_zero.mpr ha) (marker_live _),natDegree_C,marker_card,
      large_card hd,zero_add]
  refine ⟨1+V,?_,?_,?_⟩
  · rw [natDegree_add_eq_right_of_natDegree_lt
      (by rw [natDegree_one,hv]; decide : (1:F[X]).natDegree < V.natDegree),hv]
  · intro x hx
    dsimp only [V]
    rw [eval_add,eval_one,eval_mul,(marker_at _ _).mpr hx,mul_zero,add_zero]
  · intro x hx
    dsimp only [V,a]
    rw [eval_add,eval_one,eval_mul,eval_C]
    linear_combination 2*quotient_at hs h₀ h₁ hD hx

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
