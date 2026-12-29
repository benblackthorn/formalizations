module

public import BHP3SpectralComplex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import BHT4LiteralBracket
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

/- These are the original signed rectangle entries, not
   squared matrix entries or a similarity chosen after diagonalization. -/
namespace BHT4Block

open Polynomial BHP3Rect BHP3Rect.Integral BHP3Rect.Spectrum
open BHP3CRT.Cubic

private theorem g_zero (t : ℂ) : (g (2 : ℂ)⁻¹ t).eval 0 = t^3 := by
  simp only [g, generic2, eval_mul, eval_C, eval_sub, eval_add, eval_pow, eval_X, eval_ofNat]
  ring

private theorem s_zero (t : ℂ) : (s (2 : ℂ)⁻¹ t).eval 0 = t := by
  simp only [s, special2, eval_mul, eval_C, eval_sub, eval_add, eval_pow, eval_X,
    eval_ofNat, eval_one]
  ring

private theorem orbit_zero (t : ℂ) (ht : t^5 = 1) :
    (orbit t (g (2 : ℂ)⁻¹)).eval 0 = 1 ∧
    (orbit t (s (2 : ℂ)⁻¹)).eval 0 = 1 := by
  have product : t * t^2 * t^3 * t^4 = 1 := by
    calc
      _ = (t^5)^2 := by ring
      _ = _ := by rw [ht, one_pow]
  constructor
  · simp only [orbit, eval_mul, g_zero]
    rw [← mul_pow, ← mul_pow, ← mul_pow, product, one_pow]
  · simp only [orbit, eval_mul, s_zero]
    exact product

theorem first_constant (t : ℂ) (ht : IsPrimitiveRoot t 5) :
    (literal (powers t ht.pow_eq_one) (10 : ℂ)⁻¹ 1).charpoly.eval 0 = -1 := by
  have hp : (phi (X : ℂ[X])).eval 0 = 1 := by
    simp only [phi, eval_add, eval_pow, eval_one, eval_X]
    ring
  obtain ⟨hg,hs⟩ := orbit_zero t ht.pow_eq_one
  rw [BHP3Rect.Spectrum.at_root t ht, eval_mul, eval_pow, hs, eval_mul, eval_pow,
    hg, eval_mul, eval_pow, hp]
  simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_one]
  ring

theorem first_unit (t : ℂ) (ht : IsPrimitiveRoot t 5) :
    IsUnit (literal (powers t ht.pow_eq_one) (10 : ℂ)⁻¹ 1).det := by
  apply isUnit_iff_ne_zero.mpr
  rw [Matrix.det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero, first_constant t ht]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (neg_ne_zero.mpr one_ne_zero)

theorem literal_double (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (d : ℂ) :
    literal (powers ζ hζ.pow_eq_one) d 2 =
      literal (powers (ζ^2) (hζ.pow_of_coprime 2 (by decide)).pow_eq_one) d 1 := by
  let χ := powers ζ hζ.pow_eq_one
  let ψ := powers (ζ^2) (hζ.pow_of_coprime 2 (by decide)).pow_eq_one
  apply Matrix.ext
  intro a b
  change d * χ.val (2 * rect a b) = d * ψ.val (1 * rect a b)
  rw [one_mul, two_mul, χ.add, ← pow_two]
  change d * (ζ ^ (rect a b).val)^2 = d * (ζ^2)^(rect a b).val
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (rect a b).val 2]

theorem second_unit (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    IsUnit (literal (powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 2).det := by
  rw [literal_double ζ hζ]
  exact first_unit (ζ^2) (hζ.pow_of_coprime 2 (by decide))

theorem noncommutation_at_root (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    let χ := powers ζ hζ.pow_eq_one
    let d := (10 : ℂ)⁻¹
    let A := literal χ d 1
    let B := literal χ d 2
    A^10 * (B*A^10*B⁻¹) ≠ (B*A^10*B⁻¹) * A^10 :=
  literal_at_root ζ hζ (second_unit ζ hζ)

end BHT4Block
