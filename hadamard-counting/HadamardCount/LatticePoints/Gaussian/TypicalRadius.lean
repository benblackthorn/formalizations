/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.CharacterOrthonormality
import HadamardCount.LatticePoints.Gaussian.CharacterTaylor

/-!
# Counting characters with a measure of small tail

Let `μ` be a probability measure whose image modulo `K` is invariant under translation.
Suppose that `r, R ≥ 0` and `μ(‖y‖ > R) ≤ 1/16`. The Taylor approximation uses the
coordinates of `y` inside the ball of radius `R` and zero coordinates outside it.
For `‖ξ‖ ≤ r`, the error is at most `1/4` inside the ball and the squared error is
at most `4` outside it. Thus at most `2 binom(dim E + d, d)` distinct frequencies
with `‖ξ‖ ≤ r` can have all differences integral on `K`, where `d = 1 + ⌈4πrR/log 2⌉`.
-/

public section

noncomputable section
open MeasureTheory Module
open scoped BigOperators InnerProductSpace
namespace HadamardCount.LatticePoints

private lemma taylorCharacter_zero_succ (d : ℕ) : taylorCharacter (d+1) 0 = 1 := by
  unfold taylorCharacter
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private lemma taylor_uniform_error {L x : ℝ} (hx : |x| ≤ L) (d : ℕ)
    (hd : 2*L ≤ (d:ℝ)*Real.log 2) :
    ‖Complex.exp ((x:ℂ)*Complex.I) - taylorCharacter (d+2) x‖ ≤ 1/4 := by
  have H := complex_exp_dyadic_remainder ((x:ℂ)*Complex.I) (d+2)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at H
  refine H.trans ?_
  have he : Real.exp (2*|x|) ≤ (2:ℝ)^d := by
    calc Real.exp (2*|x|) ≤ Real.exp ((d:ℝ)*Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [pow_add]
  norm_num
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

/-- Let `μ` be a probability measure whose image modulo `K` is invariant under translation.
Suppose that `r, R ≥ 0` and `μ(‖y‖ > R) ≤ 1/16`. There are at most
`2 binom(dim E + d, d)` distinct frequencies of norm at most `r` with all differences
integral on `K`, where `d = ⌈4πrR/log 2⌉ + 1`. -/
theorem translate_count_from_uniform_truncated_density {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (K : AddSubgroup E) (μ : Measure E) [IsProbabilityMeasure μ]
    (hunif : (Measure.map ((↑) : E → E ⧸ K) μ).IsAddLeftInvariant)
    (r R : ℝ) (hr0 : 0 ≤ r) (hR : 0 ≤ R)
    (htail : μ.real {y : E | R < ‖y‖} ≤ 1/16)
    (ξ : ι → E) (hξ : Function.Injective ξ)
    (hint : ∀ i j, IntegralOnSubgroup K (ξ j - ξ i)) (hr : ∀ i, ‖ξ i‖ ≤ r) :
    let d := ⌈2*(2*Real.pi*r*R)/Real.log 2⌉₊ + 1
    Fintype.card ι ≤ 2 * Nat.choose (finrank ℝ E + d) d := by
  classical
  let L := 2*Real.pi*r*R
  let k := ⌈2*L/Real.log 2⌉₊
  let d := k+1
  let b := stdOrthonormalBasis ℝ E
  let S : Set E := {y | ‖y‖ ≤ R}
  have hS : MeasurableSet S := measurableSet_le measurable_norm measurable_const
  let Y := S.indicator (id : E → E)
  have hY : Measurable Y := measurable_id.indicator hS
  have hYbound (y : E) : ‖Y y‖ ≤ R := by
    by_cases hy : y ∈ S
    · simpa only [Y,Set.indicator_of_mem hy,id_eq] using (show ‖y‖ ≤ R from hy)
    · simpa only [Y,Set.indicator_of_notMem hy,norm_zero] using hR
  let X (j : Fin (finrank ℝ E)) (y : E) := ⟪b j,Y y⟫_ℝ
  let a (i : ι) (j : Fin (finrank ℝ E)) := (2*Real.pi)*⟪ξ i,b j⟫_ℝ
  have hX (j) (t : ℝ) : Integrable (fun y => Real.exp (t*X j y)) μ := by
    refine (integrable_const (Real.exp (|t| * R))).mono' ?_ (Filter.Eventually.of_forall ?_)
    · exact (Real.continuous_exp.measurable.comp (measurable_const.mul
        ((continuous_const.inner continuous_id).measurable.comp hY))).aestronglyMeasurable
    intro y
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_real_inner_le_norm (b j) (Y y)).trans (by
      simpa only [b.norm_eq_one,one_mul] using hYbound y)
  have hsum (i : ι) (y : E) : ∑ j, a i j * X j y = (2*Real.pi)*⟪ξ i,Y y⟫_ℝ := by
    simp only [a,X,mul_assoc,←Finset.mul_sum,b.sum_inner_mul_inner]
  let P i := characterTaylorPolynomial d (a i)
  have herr (i : ι) :
      (∫ y, ‖(character (ξ i) y : ℂ) - evalCoordinates X (P i) y‖^2 ∂μ) ≤ 1/2 := by
    have hev (y : E) : evalCoordinates X (P i) y =
        taylorCharacter (d+1) ((2*Real.pi)*⟪ξ i,Y y⟫_ℝ) := by
      simp only [P,eval_characterTaylorPolynomial,hsum]
    have hi (y : E) : ‖(character (ξ i) y : ℂ) - evalCoordinates X (P i) y‖^2 ≤
        1/16 + Sᶜ.indicator (fun _ : E => (4:ℝ)) y := by
      rw [hev]
      by_cases hy : y ∈ S
      · have hYY : Y y = y := Set.indicator_of_mem hy _
        rw [hYY,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy),add_zero]
        have hx : |(2*Real.pi)*⟪ξ i,y⟫_ℝ| ≤ L := by
          rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
          exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hr i) (show ‖y‖ ≤ R from hy) (norm_nonneg _) hr0))
              (by positivity)).trans_eq
              (by dsimp [L]; ring)
        have hd : 2*L ≤ (k:ℝ)*Real.log 2 :=
          (div_le_iff₀ (Real.log_pos (by norm_num))).mp (Nat.le_ceil _)
        have he := taylor_uniform_error hx k hd
        change ‖Complex.exp _ - taylorCharacter (k+2) _‖^2 ≤ _
        exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by norm_num)
      · rw [show Y y = 0 from Set.indicator_of_notMem hy _, inner_zero_right, mul_zero,
          taylorCharacter_zero_succ, Set.indicator_of_mem (hy)]
        have hj : ‖(character (ξ i) y : ℂ) - 1‖ ≤ 2 := by
          simpa only [Circle.norm_coe,norm_one,one_add_one_eq_two] using
            norm_sub_le (character (ξ i) y : ℂ) 1
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hj 2]
    have hg := (integrable_const (4:ℝ) : Integrable _ μ).indicator hS.compl
    have hrel : Sᶜ = {y : E | R < ‖y‖} := by ext y; simp [S]
    calc
      _ ≤ ∫ y, (1/16 + Sᶜ.indicator (fun _ : E => (4:ℝ)) y) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            ((integrable_const _).add hg) (Filter.Eventually.of_forall hi)
      _ ≤ _ := by
        rw [integral_add (integrable_const _) hg,integral_indicator_const _ hS.compl,
          integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,hrel]
        linarith
  simpa only [Fintype.card_fin] using translate_count_of_mean_square_polynomials
    K μ hunif ξ hξ hint X hX d P herr

end HadamardCount.LatticePoints
