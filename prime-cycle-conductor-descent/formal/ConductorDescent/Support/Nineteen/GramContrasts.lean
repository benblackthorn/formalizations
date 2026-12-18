module

public import ConductorDescent.Statements.NineteenCirculants
public import ConductorDescent.Interval.NineteenSigns
import ConductorDescent.Interval.NineteenColumns
import ConductorDescent.Support.Nineteen.UniformDigits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# The two real circulants as Gram matrices
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Finset Interval.Nineteen

variable {w v : Word}

private theorem positive_gram {ι : Type} [Fintype ι] {u : Time → ℝ}
    (E : Time → ι → ℝ)
    (gram : ∀ s t, ∑ p, E s p * E t p = 40 * u (s⁻¹ * t)) : Positive u := by
  intro x
  have squares : (∑ p, (∑ s, x s * E s p) ^ 2) =
      40 * ∑ s, ∑ t, x s * u (s⁻¹ * t) * x t := by
    simp only [pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_assoc,mul_left_comm (40 : ℝ),← gram]
    simp only [sum_mul,mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have nonneg := sum_nonneg (s := univ) (fun p _ => sq_nonneg (∑ s, x s * E s p))
  rw [squares] at nonneg
  exact nonneg_of_mul_nonneg_right nonneg (by norm_num)

private theorem gram_expansion {ι : Type} [Fintype ι] (c : ℝ)
    (u v x y : ι → ℤ) :
    ∑ p, ((u p : ℝ) + c * v p) * ((x p : ℝ) + c * y p) =
      (↑(∑ p, u p * x p) : ℝ) + c ^ 2 * ↑(∑ p, v p * y p) +
        c * (↑(∑ p, v p * x p) + ↑(∑ p, y p * u p)) := by
  push_cast
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

private theorem gram (h : Histograms w v) (c : ℝ) (hc : c ^ 2 = 5) (s t : Time) :
    ∑ p, ((column w v spike s p : ℝ) + c * column w v chi s p) *
      ((column w v spike t p : ℝ) + c * column w v chi t p) =
      40 * ((if s⁻¹ * t = 1 then 40 else 0) + 7 * c * sign w v (s⁻¹ * t)) := by
  have e := h.symmetric (s⁻¹ * t)
  rw [mul_inv_rev,inv_inv] at e
  rw [gram_expansion, h.spike_products, h.chi_products, h.cross_products, h.cross_products,
    e, hc]
  simp only [inv_mul_eq_one]
  split_ifs <;> push_cast <;> ring

/-- The two Gram matrices come from the spike plus or minus √5 times
the character column. The normalization divides both by forty. -/
theorem Fits.positive_pair {D : Profiles} (h : Fits w v D) (hw : Content w) (hv : Content v) :
    Positive (correctedKernel (sign w v)) ∧ Positive (correctedKernel (-sign w v)) := by
  have hist := h.histograms hw hv
  let E := fun (c : ℝ) (s : Time) (p : Cell Time) =>
    (column w v spike s p : ℝ) + c * column w v chi s p
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  refine ⟨positive_gram (E (Real.sqrt 5)) (gram hist _ sq),
    positive_gram (E (-Real.sqrt 5)) (fun s t => ?_)⟩
  rw [show (∑ p, E (-Real.sqrt 5) s p * E (-Real.sqrt 5) t p) = _ from
    gram hist _ ((neg_sq _).trans sq) s t]
  simp only [correctedKernel,Pi.neg_apply,Int.cast_neg,mul_neg,neg_mul]

end Order19

end ConductorDescent.Statements
