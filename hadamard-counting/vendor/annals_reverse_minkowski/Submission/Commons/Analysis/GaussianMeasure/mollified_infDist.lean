/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

open MeasureTheory Metric Filter Function Set
open scoped Topology ContDiff

namespace Commons.Analysis.GaussianMeasure

/-!
# Gaussian bounds and integrability

This module bounds powers times a Gaussian by a Gaussian with slower decay, evaluates
the Euclidean Gaussian integral, and proves that a Gaussian times a polynomial weight in
the norm is integrable.
-/
namespace MollifierAux

noncomputable section

variable {n : ℕ}

lemma pow_mul_exp_neg_half_sq_le (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    t ^ k * Real.exp (-(t^2)/2) ≤ 4 ^ k * (k.factorial : ℝ) := by
  have hexp_le : Real.exp (-(t^2)/2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hexp_le
  set m : ℕ := (k + 1) / 2 with hm
  have hkm : k ≤ 2 * m := by omega
  have hmk : m ≤ k := by omega
  have ht_le : t ^ k ≤ 1 + t ^ (2 * m) := by
    rcases le_or_gt t 1 with h | h
    · have h1 : t ^ k ≤ 1 := pow_le_one₀ ht h
      have h2 : (0:ℝ) ≤ t ^ (2*m) := pow_nonneg ht _
      linarith
    · have h2 : t ^ k ≤ t ^ (2*m) := pow_le_pow_right₀ h.le hkm
      have h3 : (1:ℝ) ≤ t^(2*m) := one_le_pow₀ h.le
      linarith
  have h2m_pos : (0:ℝ) < (m.factorial : ℝ) := by positivity
  have hmom : t ^ (2*m) * Real.exp (-(t^2)/2) ≤ 2 ^ m * (m.factorial : ℝ) := by
    have hx : 0 ≤ t^2/2 := by positivity
    have h2 := Real.pow_div_factorial_le_exp (t^2/2) hx m
    rw [div_le_iff₀ h2m_pos] at h2
    have h4 : t ^ (2*m) = 2^m * (t^2/2)^m := by
      calc t ^ (2*m) = (t^2)^m := by rw [pow_mul]
        _ = (2 * (t^2/2))^m := by congr 1; ring
        _ = 2^m * (t^2/2)^m := by rw [mul_pow]
    have hinv : Real.exp (-(t^2)/2) = (Real.exp (t^2/2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h4, hinv]
    calc 2^m * (t^2/2)^m * (Real.exp (t^2/2))⁻¹
        = 2^m * ((t^2/2)^m * (Real.exp (t^2/2))⁻¹) := by ring
      _ ≤ 2^m * ((Real.exp (t^2/2) * (m.factorial:ℝ)) * (Real.exp (t^2/2))⁻¹) := by
          gcongr
      _ = 2^m * (m.factorial:ℝ) := by
          rw [mul_comm (Real.exp (t^2/2)) (m.factorial:ℝ), mul_assoc,
            mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
  have hsum : t ^ k * Real.exp (-(t^2)/2) ≤ Real.exp (-(t^2)/2) + 2^m * (m.factorial : ℝ) := by
    have h := mul_le_mul_of_nonneg_right ht_le (Real.exp_pos (-(t^2)/2)).le
    rw [add_mul, one_mul] at h
    linarith [h, hmom]
  have hfac : (m.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hmk
  have h2m : (2:ℝ)^m ≤ 2^k := pow_le_pow_right₀ (by norm_num) hmk
  have hkfac : (1:ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h4k : (4:ℝ)^k = 2^k * 2^k := by
    rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
  have hmain : (1:ℝ) + 2^k ≤ 4^k := by
    rw [h4k]
    have h2k2 : (2:ℝ) ≤ 2^k := by
      calc (2:ℝ) = 2^1 := by norm_num
        _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
    nlinarith [h2k2]
  have hfin : Real.exp (-(t^2)/2) + 2^m * (m.factorial : ℝ) ≤ 4 ^ k * (k.factorial : ℝ) := by
    have h1 : Real.exp (-(t^2)/2) + 2^m * (m.factorial : ℝ)
        ≤ (k.factorial:ℝ) * (1 + 2^k) := by
      have h1' : Real.exp (-(t^2)/2) ≤ (k.factorial:ℝ) := le_trans hexp_le hkfac
      have h2' : 2^m * (m.factorial : ℝ) ≤ 2^k * (k.factorial : ℝ) :=
        mul_le_mul h2m hfac (Nat.cast_nonneg m.factorial) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k)
      calc Real.exp (-(t^2)/2) + 2^m * (m.factorial : ℝ)
          ≤ (k.factorial:ℝ) + 2^k * (k.factorial:ℝ) := add_le_add h1' h2'
        _ = (k.factorial:ℝ) * (1 + 2^k) := by ring
    have h2'' : (k.factorial:ℝ) * (1 + 2^k) ≤ (k.factorial:ℝ) * 4^k :=
      mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)
    have h3'' : (k.factorial:ℝ) * 4^k = 4^k * (k.factorial:ℝ) := by ring
    linarith
  exact hsum.trans hfin

/-- One-dimensional Gaussian weight bound with variance `σ ^ 2`. -/
lemma one_dim_gauss_bound (σ : ℝ) (hσ : 0 < σ) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t ^ k * Real.exp (-(t^2)/(2*σ^2)) ≤
      (4 * Real.sqrt 2 * σ)^k * (k.factorial:ℝ) * Real.exp (-(t^2)/(4*σ^2)) := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  set s : ℝ := t/σ with hs
  have hs0 : 0 ≤ s := by positivity
  have ht_eq : t = s * σ := by rw [hs]; field_simp
  have hkey : s ^ k * Real.exp (-(s^2)/4) ≤ (4*Real.sqrt 2)^k * (k.factorial:ℝ) := by
    have h := pow_mul_exp_neg_half_sq_le (s/Real.sqrt 2) (by positivity) k
    have h1 : Real.exp (-((s/Real.sqrt 2)^2)/2) = Real.exp (-(s^2)/4) := by
      congr 1
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring
    have h2 : (s/Real.sqrt 2)^k = s^k / (Real.sqrt 2)^k := by rw [div_pow]
    rw [h2, h1] at h
    have hsp : (0:ℝ) < (Real.sqrt 2)^k := by positivity
    have h3 : s ^ k * Real.exp (-(s^2)/4) * ((Real.sqrt 2)^k)⁻¹ ≤ 4^k * (k.factorial:ℝ) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
    have h4 : s ^ k * Real.exp (-(s^2)/4) ≤ 4^k * (k.factorial:ℝ) * (Real.sqrt 2)^k := by
      have h5 := mul_le_mul_of_nonneg_right h3 hsp.le
      simpa [mul_assoc, inv_mul_cancel₀ hsp.ne', mul_one] using h5
    calc s ^ k * Real.exp (-(s^2)/4) ≤ 4^k * (k.factorial:ℝ) * (Real.sqrt 2)^k := h4
      _ = (4*Real.sqrt 2)^k * (k.factorial:ℝ) := by rw [mul_pow]; ring
  rw [ht_eq]
  have e1 : (s*σ)^k = (s^k) * (σ^k) := by rw [mul_pow]
  have e2 : -((s*σ)^2)/(2*σ^2) = -(s^2)/2 := by field_simp
  have e3 : -((s*σ)^2)/(4*σ^2) = -(s^2)/4 := by field_simp
  rw [e1, e2, e3]
  have e4 : Real.exp (-(s^2)/2) = Real.exp (-(s^2)/4) * Real.exp (-(s^2)/4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e4]
  calc s^k * σ^k * (Real.exp (-(s^2)/4) * Real.exp (-(s^2)/4))
      = (s^k * Real.exp (-(s^2)/4)) * (σ^k * Real.exp (-(s^2)/4)) := by ring
    _ ≤ ((4*Real.sqrt 2)^k * (k.factorial:ℝ)) * (σ^k * Real.exp (-(s^2)/4)) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = (4*Real.sqrt 2*σ)^k * (k.factorial:ℝ) * Real.exp (-(s^2)/4) := by
        rw [mul_pow]; ring


/-- The Gaussian integral on `EuclideanSpace ℝ (Fin n)`. -/
lemma integral_gauss (σ : ℝ) (hσ : 0 < σ) :
    ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖^2/(4*σ^2)) = (4*Real.pi*σ^2)^((n:ℝ)/2) := by
  have hb : 0 < 1/(4*σ^2) := by positivity
  have hval := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) hb
  rw [finrank_euclideanSpace_fin] at hval
  have harg : ∀ w : EuclideanSpace ℝ (Fin n), Real.exp (-(1/(4*σ^2))*‖w‖^2) =
      Real.exp (-‖w‖^2/(4*σ^2)) := by
    intro w; congr 1; field_simp
  rw [show (∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-(1/(4*σ^2))*‖w‖^2))
      = ∫ w, Real.exp (-‖w‖^2/(4*σ^2)) from by
        apply integral_congr_ae; filter_upwards with w; exact harg w] at hval
  rw [hval]
  congr 2
  field_simp

lemma integrable_gauss (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) => Real.exp (-‖w‖^2/(4*σ^2))) volume := by
  by_contra h
  have hval := integral_gauss (n := n) σ hσ
  rw [integral_undef h] at hval
  have hpos : (0:ℝ) < (4*Real.pi*σ^2)^((n:ℝ)/2) :=
    Real.rpow_pos_of_pos (by positivity) _
  linarith












lemma one_add_pow_gauss_le (σ : ℝ) (hσ : 0 < σ) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t)^m * Real.exp (-t^2/(2*σ^2)) ≤
      2^m * (1 + (8*σ)^m * (m.factorial:ℝ)) * Real.exp (-t^2/(4*σ^2)) := by
  have hA : t^m * Real.exp (-t^2/(4*σ^2)) ≤ (8*σ)^m * (m.factorial:ℝ) := by
    have hs : 0 < σ * Real.sqrt 2 := by positivity
    have h := one_dim_gauss_bound (σ * Real.sqrt 2) hs m t ht
    have h1 : -(t^2)/(2*(σ*Real.sqrt 2)^2) = -t^2/(4*σ^2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
    have h2 : 4*Real.sqrt 2*(σ*Real.sqrt 2) = 8*σ := by
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc 4*Real.sqrt 2*(σ*Real.sqrt 2) = 4*σ*(Real.sqrt 2*Real.sqrt 2) := by ring
        _ = 8*σ := by rw [hs2]; ring
    have h3 : -(t^2)/(4*(σ*Real.sqrt 2)^2) = -t^2/(8*σ^2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
    rw [h1, h2, h3] at h
    have hexp1 : Real.exp (-t^2/(8*σ^2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity)
    calc t^m * Real.exp (-t^2/(4*σ^2)) ≤ (8*σ)^m * (m.factorial:ℝ) * 1 := by
          exact h.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
      _ = (8*σ)^m * (m.factorial:ℝ) := by ring
  have h2 : (1+t)^m ≤ 2^m * (1 + t^m) := by
    have hle : (1+t) ≤ 2 * max 1 t := by
      rcases le_or_gt t 1 with h' | h'
      · rw [max_eq_left h']; linarith
      · rw [max_eq_right h'.le]; linarith
    calc (1+t)^m ≤ (2*max 1 t)^m := pow_le_pow_left₀ (by linarith) hle m
      _ = 2^m * (max 1 t)^m := by rw [mul_pow]
      _ ≤ 2^m * (1 + t^m) := by
          gcongr
          rcases le_or_gt t 1 with h' | h'
          · rw [max_eq_left h', one_pow]; exact le_add_of_nonneg_right (pow_nonneg ht m)
          · rw [max_eq_right h'.le]
            exact le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
  have hexp4 : 0 < Real.exp (-t^2/(4*σ^2)) := Real.exp_pos _
  have hmain : (1 + t^m) * Real.exp (-t^2/(4*σ^2)) ≤ 1 + (8*σ)^m * (m.factorial:ℝ) := by
    have h1 : Real.exp (-t^2/(4*σ^2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity)
    have hgoal : (1 + t^m) * Real.exp (-t^2/(4*σ^2))
        = Real.exp (-t^2/(4*σ^2)) + t^m * Real.exp (-t^2/(4*σ^2)) := by ring
    rw [hgoal]
    linarith
  have h3 : 0 < (2:ℝ)^m := by positivity
  calc (1+t)^m * Real.exp (-t^2/(2*σ^2))
      ≤ 2^m * (1 + t^m) * Real.exp (-t^2/(2*σ^2)) := by
        apply mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2^m * ((1 + t^m) * Real.exp (-t^2/(4*σ^2))) * Real.exp (-t^2/(4*σ^2)) := by
        rw [show Real.exp (-t^2/(2*σ^2)) =
          Real.exp (-t^2/(4*σ^2)) * Real.exp (-t^2/(4*σ^2)) by
            rw [← Real.exp_add]; congr 1; ring]
        ring
    _ ≤ 2^m * (1 + (8*σ)^m * (m.factorial:ℝ)) * Real.exp (-t^2/(4*σ^2)) := by
        apply mul_le_mul_of_nonneg_right _ hexp4.le
        apply mul_le_mul_of_nonneg_left hmain h3.le

lemma integrable_one_add_pow_gauss (σ : ℝ) (hσ : 0 < σ) (m : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
      (1 + ‖z‖)^m * Real.exp (-‖z‖^2/(2*σ^2))) volume := by
  refine Integrable.mono' ((integrable_gauss (n := n) σ hσ).const_mul
    (2^m * (1 + (8*σ)^m * (m.factorial:ℝ)))) ?_ ?_
  · apply Continuous.aestronglyMeasurable
    fun_prop
  · filter_upwards with z
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_add_pow_gauss_le σ hσ m ‖z‖ (norm_nonneg z)



















end

end MollifierAux

open MollifierAux


end Commons.Analysis.GaussianMeasure
