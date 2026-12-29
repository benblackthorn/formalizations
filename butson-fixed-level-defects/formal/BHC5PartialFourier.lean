module

public import BHC5FourierLetter

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! Complete partial Fourier transform, in the second index only.
The row index is free. The inverse factor is 1/q, not 1/q². -/

noncomputable section
open Butson.FourierLetter
namespace Butson.SheetMeasure.Partial

variable {q : ℕ} [NeZero q] {K : Type*} [Field K]

/-- Finite character sum at frequency `i` with exponent multiplier `s`. -/
@[expose] def transform (ξ : K) (s : ZMod q) (f : ZMod q → K) (i : ZMod q) : K :=
  ∑ j : ZMod q, tone ξ (s * i * j) * f j

theorem undo {ξ : K} (hz : IsPrimitiveRoot ξ q) (s : ZMod q) (hs : s * s = 1)
    (f : ZMod q → K) (i : ZMod q) :
    transform ξ s (transform ξ (-s) f) i = (q : K) * f i := by
  calc
    _ = ∑ k : ZMod q, (∑ j : ZMod q, tone ξ (s * (i - k) * j)) * f k := by
      unfold transform
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, ← tone_add hz]
      have eq : s * i * j + -s * j * k = s * (i - k) * j := by ring
      rw [eq]
    _ = _ := by
      simp only [tone_sum hz]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [sub_self, mul_zero, ite_eq_left rfl]
      · intro k _ ne
        have h : s * (i - k) ≠ 0 := by
          intro z
          have t := congrArg (fun w => s * w) z
          change s * (s * (i - k)) = s * 0 at t
          rw [← mul_assoc, hs, one_mul, mul_zero] at t
          exact ne (sub_eq_zero.mp t).symm
        rw [ite_eq_right h, zero_mul]

/-- Synthesize the second coordinate by the positive Fourier transform. -/
@[expose] def synth (ξ : K) (w : ZMod q → ZMod q → K) (a b : ZMod q) : K :=
  transform ξ 1 (w a) b

/-- Recover frequencies in the second coordinate using the inverse phase and the factor `1/q`. -/
@[expose] def analyze (ξ : K) (f : ZMod q → ZMod q → K) (a m : ZMod q) : K :=
  (q : K)⁻¹ * transform ξ (-1) (f a) m

theorem synth_analyze {ξ : K} (hz : IsPrimitiveRoot ξ q) (hq : (q : K) ≠ 0)
    (f : ZMod q → ZMod q → K) : synth ξ (analyze ξ f) = f := by
  funext a b
  calc
    _ = (q : K)⁻¹ * transform ξ 1 (transform ξ (-1) (f a)) b := by
      change (∑ j : ZMod q, tone ξ (1 * b * j) *
          ((q : K)⁻¹ * transform ξ (-1) (f a) j)) =
        (q : K)⁻¹ * (∑ j : ZMod q, tone ξ (1 * b * j) * transform ξ (-1) (f a) j)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [undo hz 1 (one_mul _), ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

theorem analyze_synth {ξ : K} (hz : IsPrimitiveRoot ξ q) (hq : (q : K) ≠ 0)
    (w : ZMod q → ZMod q → K) : analyze ξ (synth ξ w) = w := by
  funext a m
  have h := undo hz (-1) (by simp) (w a) m
  rw [neg_neg] at h
  change (q : K)⁻¹ * transform ξ (-1) (transform ξ 1 (w a)) m = w a m
  rw [h, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

end Butson.SheetMeasure.Partial
end
