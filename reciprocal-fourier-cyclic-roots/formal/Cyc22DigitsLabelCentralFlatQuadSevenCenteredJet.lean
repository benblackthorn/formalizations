module

public import Cyc22DigitsLabelCentralFlatQuadSevenLowColumn

import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

/-- Second-order perturbation matrix with the column-dependent power shift. -/
abbrev perturb (x : Row F) (y : Quartet) : Grid F :=
  Matrix.of fun i j => fraction y j 2 * (x i)^(j.val+2)

/-- Four coefficients for reducing the fourth power using the row moments. -/
abbrev coeff4 (x : Row F) : Row F :=
  ![-(moments x).e,beta (moments x),alpha (moments x),0]

/-- Four coefficients for reducing the fifth power using the row moments. -/
abbrev coeff5 (x : Row F) : Row F :=
  ![0,-(moments x).e,beta (moments x),alpha (moments x)]

theorem reduce4 {x : Row F} (h : mass x = 0) (i : Fin 4) :
    x i ^ 4 = ∑ k, (coeff4 x k) • Matrix.vandermonde x i k := by
  rw [slot_four h,Fin.sum_univ_four]
  simp only [Matrix.vandermonde_apply,smul_eq_mul]
  change _ = -(moments x).e*x i^0 + beta (moments x)*x i^1 +
    alpha (moments x)*x i^2 + 0*x i^3
  ring

theorem reduce5 {x : Row F} (h : mass x = 0) (i : Fin 4) :
    x i ^ 5 = ∑ k, (coeff5 x k) • Matrix.vandermonde x i k := by
  rw [show x i ^ 5 = x i ^ 4 * x i by ring,slot_four h,Fin.sum_univ_four]
  simp only [Matrix.vandermonde_apply,smul_eq_mul]
  change _ = 0*x i^0 + -(moments x).e*x i^1 +
    beta (moments x)*x i^2 + alpha (moments x)*x i^3
  ring

theorem replacement (x : Row F) (y : Quartet) (j : Fin 4) :
    (replaceCol (Matrix.vandermonde x) (perturb x y) j).det =
      fraction y j 2 *
        ((Matrix.vandermonde x).updateCol j (fun i => x i ^ (j.val+2))).det := by
  rw [← Matrix.det_updateCol_smul]
  rfl

theorem perturb_sum {x : Row F} {y : Quartet} (hx : mass x = 0)
    (hy : Separated y) (hm : mass (slots y) = 0) :
    (∑ k, (replaceCol (Matrix.vandermonde x) (perturb x y) k).det) =
      vand x * (7 * (moments (slots y)).q * (moments x).q) := by
  rw [Fin.sum_univ_four,replacement,replacement,replacement,replacement,
    fraction_below hy 0 (by decide : 0 < 2) (by decide),
    fraction_below hy 1 (by decide : 0 < 2) (by decide),
    fraction_two hy hm,fraction_three hy hm,zero_mul,zero_mul,zero_add,zero_add]
  have h₂ : (fun i => x i ^ ((2 : Fin 4).val+2)) =
      fun i => ∑ k, coeff4 x k • Matrix.vandermonde x i k := funext (reduce4 hx)
  have h₃ : (fun i => x i ^ ((3 : Fin 4).val+2)) =
      fun i => ∑ k, coeff5 x k • Matrix.vandermonde x i k := funext (reduce5 hx)
  rw [h₂,h₃,Matrix.det_updateCol_sum,Matrix.det_updateCol_sum,smul_eq_mul,
    smul_eq_mul,vand_det,show coeff4 x 2 = alpha (moments x) by rfl,
    show coeff5 x 3 = alpha (moments x) by rfl]
  have hc : (1+5:F)*(2:F)⁻¹*(2:F)⁻¹ = 7 := by
    rw [show (2:F)⁻¹ = 6 by rw [← one_div]; apply (div_eq_iff _).mpr <;> decide]
    decide
  rw [← hc]
  unfold alpha
  simp only [div_eq_mul_inv]
  ring

theorem centered_jet {x : Row F} {y : Quartet} (hx : mass x = 0)
    (hy : Separated y) (hm : mass (slots y) = 0) :
    Trio (localGrid x y).det (vand x) 0
      (vand x * (7 * (moments (slots y)).q * (moments x).q)) := by
  have d : Trio (localGrid x y).det (Matrix.vandermonde x).det 0
      (∑ k, (replaceCol (Matrix.vandermonde x) (perturb x y) k).det) :=
    differential (low_grid hy hm x)
  rw [vand_det,perturb_sum hx hy hm] at d
  exact d

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
