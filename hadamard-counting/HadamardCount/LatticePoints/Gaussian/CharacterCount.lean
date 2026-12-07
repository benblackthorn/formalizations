/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.CharacterOrthonormality
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Probability.Moments.IntegrableExpMul
import HadamardCount.LatticePoints.Gaussian.Bessel

/-!
# Counting characters by polynomial approximation in L²

For a finite measure `μ`, if the coordinates have integrable exponentials, polynomial
evaluation in those coordinates is a linear map into `L²(μ)`. Suppose also that `μ` is a
probability measure and that its image modulo `K` is invariant under translation.
Distinct frequencies with differences integral on `K` then give orthonormal characters.
If each character has a polynomial approximation of total degree at most `d` with mean
squared error at most `1/2`, Bessel's inequality bounds their number by `2 binom(m + d, d)`.
Here `m` is the number of coordinates.
-/

public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace HadamardCount.LatticePoints

variable {Ω σ : Type*} [MeasurableSpace Ω]

/-- The polynomial `P` evaluated at the real coordinates `X k y`. -/
@[expose]
def evalCoordinates (X : σ → Ω → ℝ) (P : MvPolynomial σ ℂ) : Ω → ℂ :=
  fun y => MvPolynomial.eval (fun k => (X k y : ℂ)) P

private lemma holder_double (p : ℝ≥0) :
    ENNReal.HolderTriple
      ((2 * p : ℝ≥0) : ℝ≥0∞) ((2 * p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) := by
  constructor
  push_cast
  rw [ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← two_mul,
    ENNReal.mul_inv_cancel_left two_ne_zero ENNReal.ofNat_ne_top]

/-- If every `e^{tX_k}` is integrable, every polynomial in the coordinates `X_k` lies in
`Lᵖ(μ)`. -/
theorem memLp_evalCoordinates_of_exp (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : σ → Ω → ℝ) (hX : ∀ k t, Integrable (fun x => Real.exp (t * X k x)) μ)
    (P : MvPolynomial σ ℂ) (p : ℝ≥0) :
    MemLp (evalCoordinates X P) (p : ℝ≥0∞) μ := by
  have hcoord (k : σ) (r : ℝ≥0) : MemLp (fun x => (X k x : ℂ)) (r : ℝ≥0∞) μ := by
    have hs : integrableExpSet (X k) μ = Set.univ := Set.eq_univ_of_forall (hX k)
    have h0 : (0 : ℝ) ∈ interior (integrableExpSet (X k) μ) := by simp [hs]
    exact (memLp_of_mem_interior_integrableExpSet h0 r).ofReal
  unfold evalCoordinates
  induction P using MvPolynomial.induction_on generalizing p with
  | C c =>
    simpa only [evalCoordinates, MvPolynomial.eval_C] using (memLp_const (μ := μ) (p := p) c)
  | add P Q hp hq =>
    simpa only [evalCoordinates, MvPolynomial.eval_add, Pi.add_def] using (hp p).add (hq p)
  | mul_X P k hp =>
    have := holder_double p
    simpa only [evalCoordinates, MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      (hp (2*p)).fun_mul (hcoord k (2*p)) (r := (p : ℝ≥0∞))

theorem evalCoordinates_memL2 (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : σ → Ω → ℝ) (hX : ∀ k t, Integrable (fun x => Real.exp (t * X k x)) μ)
    (P : MvPolynomial σ ℂ) : MemLp (evalCoordinates X P) 2 μ :=
  memLp_evalCoordinates_of_exp μ X hX P 2

/-- Evaluation of polynomials at the coordinates, as a linear map into `L²(μ)`. -/
@[expose]
def polynomialEvaluationL2 (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : σ → Ω → ℝ) (hX : ∀ k t, Integrable (fun x => Real.exp (t * X k x)) μ) :
    MvPolynomial σ ℂ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun P := (evalCoordinates_memL2 μ X hX P).toLp _
  map_add' P Q := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun y => by simp [evalCoordinates]
  map_smul' c P := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun y => by simp [evalCoordinates]

lemma polynomialEvaluationL2_ae (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : σ → Ω → ℝ) (hX : ∀ k t, Integrable (fun x => Real.exp (t * X k x)) μ)
    (P : MvPolynomial σ ℂ) : polynomialEvaluationL2 μ X hX P =ᵐ[μ] evalCoordinates X P :=
  (evalCoordinates_memL2 μ X hX P).coeFn_toLp

/-- The squared norm of a class in `L²(μ)` is the integral of the squared absolute value
of a representative. -/
theorem complex_L2_norm_square (μ : Measure Ω) (f : Lp ℂ 2 μ) :
    ‖f‖^2 = ∫ y, ‖f y‖^2 ∂μ := by
  calc
    ‖f‖^2 = RCLike.re ⟪f,f⟫_ℂ := norm_sq_eq_re_inner f
    _ = ∫ y, RCLike.re ⟪f y, f y⟫_ℂ ∂μ := by
      rw [MeasureTheory.L2.inner_def, integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y =>
      (norm_sq_eq_re_inner (𝕜 := ℂ) (f y)).symm)

/-- Let `μ` be a probability measure whose image modulo `K` is invariant under translation.
Let `ξ` be injective with all differences integral on `K`, and let the coordinates
`X_k` have integrable exponentials. If each character has a polynomial approximation
of total degree at most `d` with mean squared error at most `1/2`, there are at most
`2 binom(m + d, d)` frequencies for `m` coordinates. -/
theorem translate_count_of_mean_square_polynomials
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype σ] [Fintype ι]
    (K : AddSubgroup E) (μ : Measure E) [IsProbabilityMeasure μ]
    (hunif : (Measure.map ((↑) : E → E ⧸ K) μ).IsAddLeftInvariant)
    (ξ : ι → E) (hξ : Function.Injective ξ)
    (hint : ∀ i j, IntegralOnSubgroup K (ξ j - ξ i))
    (X : σ → E → ℝ) (hX : ∀ k t, Integrable (fun y => Real.exp (t * X k y)) μ)
    (d : ℕ) (P : ι → MvPolynomial.restrictTotalDegree σ ℂ d)
    (herr : ∀ i,
      (∫ y, ‖(character (ξ i) y : ℂ) - evalCoordinates X (P i) y‖^2 ∂μ) ≤ 1/2) :
    Fintype.card ι ≤ 2 * Nat.choose (Fintype.card σ + d) d := by
  let ev := (polynomialEvaluationL2 μ X hX).comp
    (MvPolynomial.restrictTotalDegree σ ℂ d).subtype
  apply orthonormal_card_le_two_choose_of_polynomials d ev _
    (orthonormal_character_of_uniform_quotient K μ hunif ξ hξ hint) P
  intro i
  rw [complex_L2_norm_square]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (herr i)
  filter_upwards [Lp.coeFn_sub (characterL2 μ (ξ i)) (ev (P i)), characterL2_ae μ (ξ i),
    polynomialEvaluationL2_ae μ X hX (P i : MvPolynomial σ ℂ)] with y hsub hchar hpoly
  change ev (P i) y = evalCoordinates X (P i) y at hpoly
  simp only [hsub, Pi.sub_apply, hchar, hpoly]

end HadamardCount.LatticePoints
