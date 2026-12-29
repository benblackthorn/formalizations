module

public import BHT4BlockReduction
public import BHP3GaussIntegral
public import BHP3GaussComplex
public import BHT4QuinticBase
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Fin

public section

/- Lift the integral word by two homomorphisms on one graph.
   No field map from the fifth cyclotomic field or from ℂ to a finite
   field is assumed. The observed coordinate is a Fourier coordinate. -/
namespace BHT4Block
open BHP3Minor.Lift renaming Raw → Mat

open BHP3Rect.Gauss BHP3Rect.Integral BHP3CRT.Cubic.Quintic

section Inverse

variable {K : Type*} [CommRing K]

/-- Generic three-dimensional block with its scalar normalization. -/
@[expose] def normalized (d t : K) : Mat K := d • genericBlock t

/-- Additive commutator of `A¹⁰` and its conjugate `B A¹⁰ B⁻¹`. -/
noncomputable def bracket (A B : Mat K) : Mat K := raw A B B⁻¹

private theorem partner (t : K) (h : t^5 = 1) :
    genericBlock t * genericBlock (t^4) = (4 : K) • (1 : Mat K) := by
  have e2 : (t^4)^2 = t^3 := by
    calc
      _ = t^5*t^3 := by ring
      _ = _ := by rw [h, one_mul]
  have e3 : (t^4)^3 = t^2 := by
    calc
      _ = (t^5)^2*t^2 := by ring
      _ = _ := by rw [h, one_pow, one_mul]
  have e4 : (t^4)^4 = t := by
    calc
      _ = (t^5)^3*t := by ring
      _ = _ := by rw [h, one_pow, one_mul]
  unfold genericBlock
  rw [e2,e3,e4]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_fin_three]
  · change (0 : K)*0 + t^3*(2*t^2) + (-t)*(-(2*t^4)) = 4*1
    calc
      _ = 4*t^5 := by ring
      _ = _ := by rw [h]
  · change 0*t^2 + t^3*t^4 + (-t)*t = 4*0
    calc
      _ = t^2*(t^5-1) := by ring
      _ = _ := by rw [h]; ring
  · change 0*(-(t^4)) + t^3*t + (-t)*t^3 = 4*0
    ring
  · change 2*t^3*0 + t*(2*t^2) + t^4*(-(2*t^4)) = 4*0
    calc
      _ = 2*t^3*(1-t^5) := by ring
      _ = _ := by rw [h]; ring
  · change 2*t^3*t^2 + t*t^4 + t^4*t = 4*1
    calc
      _ = 4*t^5 := by ring
      _ = _ := by rw [h]
  · change 2*t^3*(-(t^4)) + t*t + t^4*t^3 = 4*0
    calc
      _ = t^2*(1-t^5) := by ring
      _ = _ := by rw [h]; ring
  · change (-(2*t))*0 + t^4*(2*t^2) + t^2*(-(2*t^4)) = 4*0
    ring
  · change (-(2*t))*t^2 + t^4*t^4 + t^2*t = 4*0
    calc
      _ = t^3*(t^5-1) := by ring
      _ = _ := by rw [h]; ring
  · change (-(2*t))*(-(t^4)) + t^4*t + t^2*t^3 = 4*1
    calc
      _ = 4*t^5 := by ring
      _ = _ := by rw [h]

theorem normalized_inverse (d t : K) (hd : 2*d = 1) (h : t^5 = 1) :
    (normalized d (t^3))⁻¹ = normalized d (t^2) := by
  have e : (t^3)^4 = t^2 := by
    calc
      _ = (t^5)^2*t^2 := by ring
      _ = _ := by rw [h, one_pow, one_mul]
  have e5 : (t^3)^5 = 1 := by
    calc
      _ = (t^5)^3 := by ring
      _ = _ := by rw [h, one_pow]
  have scalar : d*d*4 = 1 := by
    calc
      _ = (2*d)^2 := by ring
      _ = _ := by rw [hd, one_pow]
  have prod := partner (t^3) e5
  rw [e] at prod
  apply Matrix.inv_eq_right_inv
  unfold normalized
  rw [Matrix.smul_mul, Matrix.mul_smul, prod, smul_smul, smul_smul, scalar, one_smul]

theorem bracket_formula (d t : K) (hd : 2*d = 1) (h : t^5 = 1) :
    bracket (normalized d t) (normalized d (t^3)) 0 0 = d^22 * entry t := by
  unfold bracket
  rw [normalized_inverse d t hd h]
  exact scale_entry d t

end Inverse

theorem integral_nonzero : entry (generator equation) ≠ 0 := by
  intro e
  have w := congrArg (residue equation) e
  rw [map_entry, residue_gen, raw_seven, map_zero] at w
  exact (by decide : (7 : BHP3Minor.F) ≠ 0) w

theorem quintic_nonzero : entry z ≠ 0 := by
  intro e
  apply integral_nonzero
  apply faithful equation rotation rotates
  rw [map_entry, base_gen, e, map_zero]

theorem complex_nonzero (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    bracket (normalized (1/2) ζ) (normalized (1/2) (ζ^3)) 0 0 ≠ 0 := by
  obtain ⟨η,hη,hz⟩ := chosen_embedding ζ hζ
  have h5 : ζ^5 = 1 := by rw [← hz, ← map_pow, fifth, map_one]
  have nonzero : entry ζ ≠ 0 := by
    intro e
    apply quintic_nonzero
    apply hη
    rw [map_entry, hz, e, map_zero]
  rw [bracket_formula (1/2) ζ (by ring) h5]
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero one_ne_zero two_ne_zero)) nonzero

theorem complex_not_commuting (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    let A := normalized (1/2) ζ
    let B := normalized (1/2) (ζ^3)
    A^10 * (B*A^10*B⁻¹) ≠ (B*A^10*B⁻¹) * A^10 := by
  intro A B e
  apply complex_nonzero ζ hζ
  change (A^10 * (B*A^10*B⁻¹) - (B*A^10*B⁻¹) * A^10) 0 0 = 0
  rw [e, sub_self]; rfl

end BHT4Block
