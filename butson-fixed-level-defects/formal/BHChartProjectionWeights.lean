module

import BHOcticPhase
public import BHChartProjectionStatement

import BHC5LiteralClock
import BHP7LiteralRoot

public section

noncomputable section

namespace BHChartProjection

open BHPrintedPair.P8 (base table positive)
open Butson.FourierLetter (tone tone_add)
open Butson.SheetMeasure.Partial (tone_neg)
open scoped ComplexConjugate

open BHOcticPhase (square root_parts)

private theorem power_parts (t : ZMod 8) :
    (component false t : ℝ) + Real.sqrt 2 * component true t =
      2 * (tone (positive 8) t).re := by
  have h3 : positive 8 ^ 3 = positive 8 * Complex.I := by
    rw [pow_succ, square, mul_comm]
  have h4 : positive 8 ^ 4 = -1 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, square, Complex.I_sq]
  have h5 : positive 8 ^ 5 = -positive 8 := by rw [pow_succ, h4, neg_one_mul]
  have h6 : positive 8 ^ 6 = -Complex.I := by
    rw [show 6 = 4 + 2 by rfl, pow_add, h4, square, neg_one_mul]
  have h7 : positive 8 ^ 7 = -(positive 8 * Complex.I) := by
    rw [pow_succ, h6, neg_mul, mul_comm]
  change Fin 8 at t
  fin_cases t <;>
    norm_num [component, tone, ZMod.val, h3, h4, h5, h6, h7, square,
      Complex.mul_re, root_parts.1, root_parts.2] <;> ring

private theorem coefficient (i k j : Fin 6) (imag : Bool) :
    (weight false i k j imag : ℝ) + Real.sqrt 2 * weight true i k j imag =
      2 * (if imag then (base i j * conj (base k j)).im
           else (base i j * conj (base k j)).re) := by
  have primitive : IsPrimitiveRoot (positive 8) 8 :=
    Butson.EightGap.Spin.Digits.Six.literalRoot_primitive
  have product : base i j * conj (base k j) = tone (positive 8) (table i j - table k j) := by
    change tone (positive 8) (table i j) * conj (tone (positive 8) (table k j)) = _
    rw [tone_neg primitive, sub_eq_add_neg, tone_add primitive]
  rw [weight, weight, power_parts, product]
  have h6 : tone (positive 8) (6 : ZMod 8) = -Complex.I := by
    change positive 8 ^ 6 = -Complex.I
    rw [show 6 = 2 * 3 by rfl, pow_mul, square, pow_succ, Complex.I_sq, neg_one_mul]
  cases imag
  · simp
  · simp only [ite_true, tone_add primitive _ 6, h6, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]
    ring

/-- Twice the real or imaginary part of one linearized orthogonality equation. -/
@[expose] def splitRow (X : Matrix (Fin 6) (Fin 6) ℝ) (i k : Fin 6) (imag : Bool) : ℝ :=
  ∑ j, ((weight false i k j imag : ℝ) + Real.sqrt 2 * weight true i k j imag) *
    (X i j - X k j)

private theorem splitRow_eq (X : Matrix (Fin 6) (Fin 6) ℝ) (i k : Fin 6) (imag : Bool) :
    let z := ∑ j, base i j * conj (base k j) *
      (Complex.ofRealHom (X i j) - Complex.ofRealHom (X k j))
    splitRow X i k imag = 2 * if imag then z.im else z.re := by
  unfold splitRow
  cases imag <;>
    simp only [coefficient, Bool.false_eq_true, ite_false, ite_true,
      Complex.re_sum, Complex.im_sum, Finset.mul_sum] <;>
    refine Finset.sum_congr rfl (fun j _ => ?_) <;>
    simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem rows_iff (X : Matrix (Fin 6) (Fin 6) ℝ) :
    X ∈ BHPrintedPair.P8.rows Complex.ofRealHom base ↔
    ∀ i k : Fin 6, i < k → ∀ imag, splitRow X i k imag = 0 := by
  constructor
  · intro h i k lt imag
    rw [splitRow_eq]
    rw [h i k lt.ne]
    simp
  · intro h
    have ordered (i k : Fin 6) (lt : i < k) :
        (∑ j, base i j * conj (base k j) *
          (Complex.ofRealHom (X i j) - Complex.ofRealHom (X k j))) = 0 := by
      have re := h i k lt false
      have im := h i k lt true
      rw [splitRow_eq] at re im
      apply Complex.ext
      · simpa using re
      · simpa using im
    intro i k ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ordered i k lt
    · have rev := congrArg (fun z : ℂ => -conj z) (ordered k i gt)
      have hc (x : ℝ) : conj (Complex.ofRealHom x) = Complex.ofRealHom x :=
        Complex.conj_ofReal x
      simp only [map_sum, map_mul, map_sub, starRingEnd_self_apply, hc,
        map_zero, neg_zero, ← Finset.sum_neg_distrib] at rev
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) rev
      ring

end BHChartProjection
end
