module

public import BHT1PhaseEstimate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

import BHT1SkewProduct
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/- Uniform pointwise envelope on any finite unit spectrum, with
   multiplicities intact. No ordering or continuity of its labels. -/
namespace Butson.TensorScale

open scoped ComplexConjugate

/-- Constant in the normalized trace estimate for determinant of bounded order. -/
noncomputable def phaseConstant (D q : ℕ) : ℝ :=
  Real.sqrt D + ((q : ℝ) * D)^3 * (2 * Real.sqrt D)^3

variable {ι : Type*} [Fintype ι] (v : ι → ℂ)

theorem dispersion (hu : ∀ i, ‖v i‖ = 1) {z : ℂ}
    (mean : ∑ i, v i = (Fintype.card ι : ℂ) * z) :
    (∑ i, ‖v i - z‖^2) = (Fintype.card ι : ℝ) * (1 - mass z) := by
  have row : (∑ i, (v i * conj z).re) = (Fintype.card ι : ℝ) * mass z := by
    rw [← Complex.re_sum,← Finset.sum_mul,mean,mul_assoc,Complex.mul_conj,
      ← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]; rfl
  calc
    _ = ∑ i, ((1 : ℝ) + mass z - 2*(v i * conj z).re) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
        Complex.normSq_eq_norm_sq (v i),hu i,one_pow,Complex.normSq_eq_norm_sq z]; rfl
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,row,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      ring

theorem phase_of_spectrum (hu : ∀ i, ‖v i‖ = 1) (fixed : ∃ i, v i = 1)
    {q : ℕ} (hq : 0 < q) (order : (∏ i, v i)^q = 1)
    {z : ℂ} (mean : ∑ i, v i = (Fintype.card ι : ℂ) * z) :
    PhaseBound (phaseConstant (Fintype.card ι) q) z := by
  obtain ⟨j,hj⟩ := fixed
  have dn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  let D : ℝ := Fintype.card ι
  have d : 0 < D := by dsimp only [D]; exact_mod_cast dn
  have unit : ‖z‖ ≤ 1 := by
    have e := norm_sum_le Finset.univ v
    rw [mean,norm_mul,Complex.norm_natCast] at e
    have f : D * ‖z‖ ≤ D := by
      simpa only [hu,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using e
    by_contra bad
    exact (not_lt_of_ge f) (lt_mul_of_one_lt_right d (lt_of_not_ge bad))
  have loss : 0 ≤ 1 - mass z :=
    sub_nonneg.mpr (show ‖z‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg z) unit)
  have spread (i : ι) : ‖v i - z‖ ≤ Real.sqrt D * Real.sqrt (1-mass z) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg D)
      (Real.sqrt_nonneg (1 - mass z)))).mp
    rw [mul_pow,Real.sq_sqrt d.le,Real.sq_sqrt loss]
    calc
      _ ≤ ∑ k, ‖v k - z‖^2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg ‖v k - z‖) (Finset.mem_univ i)
      _ = _ := dispersion v hu mean
  have start : ‖z - 1‖ ≤ Real.sqrt D * Real.sqrt (1-mass z) := by
    rw [show z - 1 = -(1-z) by ring,norm_neg,← hj]
    exact spread j
  have near (i : ι) : ‖v i - 1‖ ≤ 2 * Real.sqrt D * Real.sqrt (1-mass z) := by
    calc
      _ = ‖(v i - z) + (z - 1)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ Real.sqrt D * Real.sqrt (1-mass z) + Real.sqrt D * Real.sqrt (1-mass z) :=
        add_le_add (spread i) start
      _ = _ := by ring
  let W := ((q : ℝ) * D)^3 * (2 * Real.sqrt D)^3
  have w : 0 ≤ W := by unfold W; positivity
  change PhaseBound (Real.sqrt D + W) z
  refine ⟨by positivity,unit,start.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right w) (Real.sqrt_nonneg _)),?_⟩
  have all := total_skew v hu hq mean order dn
    (R := 2 * Real.sqrt D * Real.sqrt (1-mass z)) (by positivity) near
  have cube : Real.sqrt (1-mass z)^3 = (1-mass z) * Real.sqrt (1-mass z) := by
    calc
      _ = Real.sqrt (1-mass z)^2 * Real.sqrt (1-mass z) := by ring
      _ = _ := by rw [Real.sq_sqrt loss]
  calc
    _ ≤ ((q : ℝ)*D)^3 * (2*Real.sqrt D * Real.sqrt (1-mass z))^3 := all
    _ = W * (1-mass z) * Real.sqrt (1-mass z) := by
      rw [mul_pow (2*Real.sqrt D) (Real.sqrt (1-mass z)),cube]
      unfold W
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Real.sqrt_nonneg D)) loss) (Real.sqrt_nonneg _)

end Butson.TensorScale
