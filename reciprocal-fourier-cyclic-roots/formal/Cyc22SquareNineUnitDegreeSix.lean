module

public import Cyc22SquareNineUnitSample
public import Mathlib.Algebra.Polynomial.Coeff

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSix.Upper
  renaming Jet → Reduced

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Signs

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators Classical
open Polynomial

namespace Cyc22.Rect.Grading.Regular.Singleton.Decade.Residue

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
  hiding X
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
  (wave_pow wave_order)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
  (series E1 E2 E3 E4 E5 E6 series_pow integral_divisor)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Exponent combining two negative products and a shifted linear term. -/
@[expose] def unitExponent (a b c d e y t : Z) : Z :=
  -a*d-b*e+(y-c)*t

/-- Difference of sixth powers for the two assignments of the first pair. -/
@[expose] def unitPair6 (a b c d e y t : Z) : Z :=
  unitExponent a b c d e y t ^ 6 - unitExponent a b c e d y t ^ 6

/-- Alternating sixth-power expression for the three selected positions. -/
@[expose] def unitSix (a b c d e y t : Z) : Z :=
  unitPair6 a b c d e y t - unitPair6 a c b d e y t + unitPair6 b c a d e y t

private noncomputable def unitMonomial (u : Z) : Integral := X^u.val

private noncomputable def unitComponent (σ : Signs) (a b c d e y : Z) : Integral :=
  ∑ t : Z, (σ t : Integral) *
    (unitMonomial (unitExponent a b c d e y t) -
     unitMonomial (unitExponent a b c e d y t))

private noncomputable def unitProbe (σ : Signs) (a b c d e y : Z) : Integral :=
  unitComponent σ a b c d e y -
  unitComponent σ a c b d e y +
  unitComponent σ b c a d e y

private theorem eval_unit_monomial {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (w : Frame.MapKey) (u : Z) :
    aeval (wave q w 1) (unitMonomial u) = wave q w u := by
  have cast : (u.val : Z) = u := (by decide : ∀ x : Z, (x.val : Z) = x) u
  rw [unitMonomial,aeval_X_pow,wave_pow hq,cast]

private theorem eval_unit_component {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (w : Frame.MapKey) (σ : Signs) (a b c d e y : Z) :
    aeval (wave q w 1) (unitComponent σ a b c d e y) =
      bracket d e (ray q w a) (ray q w b) * scan σ (ray q w c) (ray q w y) := by
  simp only [unitComponent,map_sum,map_mul,map_intCast,map_sub,eval_unit_monomial hq]
  unfold scan bracket ray
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have split (d e : Z) : unitExponent a b c d e y t =
      (a*(-d)+b*(-e))+(c*(-t)+y*t) := by unfold unitExponent; ring
  rw [split d e,split e d]
  simp only [wave_add hq]
  ring

private theorem eval_unit_probe {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (w : Frame.MapKey) (σ : Signs) (a b c d e y : Z)
    (h : TriZero σ d e (ray q w a) (ray q w b) (ray q w c) (ray q w y)) :
    aeval (wave q w 1) (unitProbe σ a b c d e y) = 0 := by
  simpa only [TriZero,unitProbe,map_sub,map_add,eval_unit_component hq] using h

private theorem unit_monomial_coeff (u : Z) :
    (route (unitMonomial u)).coeff 6 = 1012500*u^6 := by
  have cast : (u.val : Z) = u := (by decide : ∀ x : Z, (x.val : Z) = x) u
  have eq : (u.val : Reduced) = C u :=
    (map_natCast (C : Z →+* Reduced) u.val).symm.trans (congrArg C cast)
  obtain ⟨k,hk⟩ := series_pow (X : Reduced) u.val
  rw [unitMonomial,map_pow,routeX,hk,eq,coeff_add,coeff_X_pow_mul',
    ite_eq_right (by decide : ¬ 7 ≤ 6),add_zero]
  have sx : series (X : Reduced) (C u) =
      1 + C (30*u)*X^1 + C (450*u^2)*X^2 + C (4500*u^3)*X^3 +
      C (33750*u^4)*X^4 + C (202500*u^5)*X^5 + C (1012500*u^6)*X^6 := by
    simp only [series,E1,E2,E3,E4,E5,E6,map_mul,map_pow,map_ofNat]
    ring
  rw [sx]
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_one]
  norm_num

private theorem unit_component_coeff (σ : Signs) (a b c d e y : Z) :
    (route (unitComponent σ a b c d e y)).coeff 6 =
      1012500 * ∑ t : Z, (σ t : Z) * unitPair6 a b c d e y t := by
  rw [unitComponent,map_sum,Polynomial.finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_mul,map_intCast,map_sub]
  have co : (σ t : Reduced) = C (σ t : Z) :=
    (map_intCast (C : Z →+* Reduced) (σ t)).symm
  rw [co,coeff_C_mul,coeff_sub,unit_monomial_coeff,unit_monomial_coeff]
  unfold unitPair6
  ring

private theorem unit_probe_coeff (σ : Signs) (a b c d e y : Z) :
    (route (unitProbe σ a b c d e y)).coeff 6 =
      1012500 * formSum σ (unitSix a b c d e y) := by
  rw [unitProbe,map_add,map_sub,coeff_add,coeff_sub,
    unit_component_coeff,unit_component_coeff,unit_component_coeff,←mul_sub,←mul_add]
  unfold formSum
  apply congrArg (1012500 * ·)
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  unfold unitSix
  ring

/-- Integral cyclotomic divisibility of the actual signed probe, not a converse. -/
theorem degree_six_vanish {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (w : Frame.MapKey) (σ : Signs) (a b c d e y : Z)
    (h : TriZero σ d e (ray q w a) (ray q w b) (ray q w c) (ray q w y)) :
    formSum σ (unitSix a b c d e y) = 0 := by
  obtain ⟨z,hz⟩ := integral_divisor (wave_order hq w) (eval_unit_probe hq w σ a b c d e y h)
  have zero : (route (unitProbe σ a b c d e y)).coeff 6 = 0 := by
    rw [hz,map_mul,routePhi,mul_assoc,coeff_X_pow_mul',ite_eq_right (by decide : ¬ 10 ≤ 6)]
  rw [unit_probe_coeff] at zero
  exact (mul_eq_zero.mp zero).resolve_left (by decide)

end Cyc22.Rect.Grading.Regular.Singleton.Decade.Residue
