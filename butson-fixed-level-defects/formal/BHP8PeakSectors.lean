module

public import BHP8PeakTails
public import BHP8PeakLimits
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Basic

public section

/- Four components, each of probability 1/4. The optional weight is
   conditional on the same component, not an independent clock factor. -/
noncomputable section
namespace BHP8.Peak
open Filter
open scoped Real Topology

/-- Weighted mean of four moment sequences evaluated at the same tensor exponent. -/
@[expose] def four (w : Fin 4 → ℝ) (a b c d : ℕ → ℝ) (r : ℕ) : ℝ :=
  (w 0 * a r + w 1 * b r + w 2 * c r + w 3 * d r) / 4

/-- Combine the principal circle moment with three equal nonidentity moments. -/
@[expose] def realIntegral (w : Fin 4 → ℝ) : ℕ → ℝ :=
  four w first cyclicTail cyclicTail cyclicTail

/-- Combine the joint identity moment, two odd sectors and the half-turn sector. -/
@[expose] def jointIntegral (w : Fin 4 → ℝ) : ℕ → ℝ :=
  four w joint oddTail evenTail oddTail

private theorem small {s f : ℕ → ℝ} (ps : ∀ n, 0 ≤ s n)
    (h : Tendsto (fun n => s n * rho ^ n) atTop (𝓝 0))
    (hf : ∀ n, |f n| ≤ rho ^ n) :
    Tendsto (fun n => s n * f n) atTop (𝓝 0) := by
  have l := h.neg
  rw [neg_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l h ?_ ?_
  · intro n
    have b := mul_le_mul_of_nonneg_left (abs_le.mp (hf n)).1 (ps n)
    rw [mul_neg] at b
    exact b
  · intro n
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hf n)).2 (ps n)

private theorem combine (w : Fin 4 → ℝ) {a b c d s : ℕ → ℝ} {x : ℝ}
    (ha : Tendsto (fun n => s n * a n) atTop (𝓝 x))
    (hb : Tendsto (fun n => s n * b n) atTop (𝓝 0))
    (hc : Tendsto (fun n => s n * c n) atTop (𝓝 0))
    (hd : Tendsto (fun n => s n * d n) atTop (𝓝 0)) :
    Tendsto (fun n => s n * four w a b c d n) atTop (𝓝 (w 0 * x / 4)) := by
  have h := ((((tendsto_const_nhds (x := w 0)).mul ha).add
    ((tendsto_const_nhds (x := w 1)).mul hb)).add
    ((tendsto_const_nhds (x := w 2)).mul hc)).add
    ((tendsto_const_nhds (x := w 3)).mul hd)
  simp only [mul_zero, add_zero] at h
  refine (h.div (tendsto_const_nhds (x := (4 : ℝ))) (by norm_num)).congr'
    (Eventually.of_forall ?_)
  intro n
  unfold four
  rw [Pi.div_apply]
  ring

theorem real_limit (w : Fin 4 → ℝ) :
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * realIntegral w r) atTop
      (𝓝 (w 0 * alpha / 4)) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * rho ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (sq_nonneg rho)
      (by unfold rho; norm_num)).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr' (Eventually.of_forall ?_)
    intro n
    rw [pow_one, ← pow_mul, Nat.mul_comm 2 n, pow_mul,
      Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (pow_nonneg (by unfold rho; norm_num) n)]
  have e := small (s := fun n => Real.sqrt (n : ℝ)) (f := cyclicTail)
    (fun _ => Real.sqrt_nonneg _) h (fun n => (tails n).1)
  exact combine w (a := first) (b := cyclicTail) (c := cyclicTail) (d := cyclicTail)
    (s := fun n => Real.sqrt (n : ℝ)) circle e e e

theorem joint_limit (w : Fin 4 → ℝ) :
    Tendsto (fun r : ℕ => (r : ℝ)^3 * jointIntegral w r) atTop
      (𝓝 (w 0 * (27 / π) / 4)) := by
  let s (n : ℕ) := (n : ℝ)^3
  have p : ∀ n, 0 ≤ s n := by intro n; unfold s; positivity
  have h : Tendsto (fun n => s n * rho ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 3
      (by unfold rho; norm_num) (by unfold rho; norm_num)
  have o := small (f := oddTail) p h (fun n => (tails n).2.1)
  have e := small (f := evenTail) p h (fun n => (tails n).2.2)
  exact combine w (a := joint) (b := oddTail) (c := evenTail) (d := oddTail)
    (s := s) rotations o e o

end BHP8.Peak
end
