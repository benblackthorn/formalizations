/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.CharacterTaylor

/-!
# The binomial count from polynomial approximation in one variable

Let `μ` be a probability measure whose image modulo a subgroup `K` is invariant under
translation, and let the frequencies `ξ_i` be distinct with all differences integral on
`K`. The characters `y ↦ e^{2πi⟨ξ_i, y⟩}` are then orthonormal in `L²(μ)`. Substituting a
linear form in the coordinates into a polynomial in one variable approximates each of
them. When each approximation has mean squared error at most `1/2` and degree at most
`d`, Bessel's inequality bounds the number of frequencies by `2 binom(dim + d, d)`, as
in the proof of Proposition 2.3.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped BigOperators InnerProductSpace

namespace HadamardCount.LatticePoints

section Polynomials

variable {σ : Type*} [Fintype σ]

private def realLinearPolynomial (a : σ → ℝ) : MvPolynomial σ ℂ :=
  ∑ k, (a k : ℂ) • MvPolynomial.X k

private lemma realLinearPolynomial_degree (a : σ → ℝ) :
    (realLinearPolynomial a).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X k).le

/-- Substitute the linear form `∑ a_k x_k` into a polynomial in one variable of degree
at most `d`. The result has total degree at most `d`. -/
@[expose]
def polynomialOnLinearCoordinates (d : ℕ) (p : Polynomial ℂ)
    (hp : p.natDegree ≤ d) (a : σ → ℝ) :
    MvPolynomial.restrictTotalDegree σ ℂ d :=
  ⟨∑ j ∈ p.support, (p.coeff j) • (∑ k, (a k : ℂ) • MvPolynomial.X k) ^ j, by
    change (∑ j ∈ p.support, (p.coeff j) • (realLinearPolynomial a) ^ j) ∈
      MvPolynomial.restrictTotalDegree σ ℂ d
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    apply (MvPolynomial.totalDegree_smul_le _ _).trans
    apply (MvPolynomial.totalDegree_pow _ _).trans
    calc
      j * (realLinearPolynomial a).totalDegree ≤ j * 1 :=
        Nat.mul_le_mul_left j (realLinearPolynomial_degree a)
      _ ≤ d := by simpa only [Nat.mul_one] using (p.le_natDegree_of_mem_supp j hj).trans hp⟩

lemma eval_polynomialOnLinearCoordinates {Ω : Type*} (X : σ → Ω → ℝ)
    (y : Ω) (d : ℕ) (p : Polynomial ℂ) (hp : p.natDegree ≤ d) (a : σ → ℝ) :
    evalCoordinates X (polynomialOnLinearCoordinates d p hp a) y =
      p.eval ((∑ k, a k * X k y : ℝ) : ℂ) := by
  have hL : MvPolynomial.eval (fun k => (X k y : ℂ)) (realLinearPolynomial a) =
      ((∑ k, a k * X k y : ℝ) : ℂ) := by
    simp only [realLinearPolynomial, map_sum, MvPolynomial.smul_eval,
      MvPolynomial.eval_X, Complex.ofReal_sum, Complex.ofReal_mul]
  change MvPolynomial.eval (fun k => (X k y : ℂ))
    (∑ j ∈ p.support, (p.coeff j) • (realLinearPolynomial a)^j) = _
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [map_sum, MvPolynomial.smul_eval, map_pow, hL]

end Polynomials

/-- Let `μ` be a probability measure whose image modulo `K` is invariant under
translation and which satisfies `SubgaussianMeasure μ c`, and let `ξ` be injective with
`‖ξ i‖ ≤ r` and every difference `ξ j - ξ i` integral on `K`. Suppose every real random
variable `T` with `E[e^{sT}] ≤ e^{vs²/2}`, where `v = c(2πr)²`, has a polynomial of degree
at most `d` that approximates `e^{iT}` with mean squared error at most `1/2`. Then there
are at most `2 binom(dim E + d, d)` frequencies. -/
theorem binomial_of_scalar_character_approximation {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (K : AddSubgroup E) (μ : Measure E) [IsProbabilityMeasure μ]
    (hunif : (Measure.map ((↑) : E → E ⧸ K) μ).IsAddLeftInvariant)
    (c r v : ℝ) (hc : 0 ≤ c) (hv : v = c*(2*Real.pi*r)^2)
    (hmgf : SubgaussianMeasure μ c)
    (ξ : ι → E) (hξ : Function.Injective ξ)
    (hint : ∀ i j, IntegralOnSubgroup K (ξ j - ξ i))
    (hr : ∀ i, ‖ξ i‖ ≤ r) (d : ℕ)
    (happrox : ∀ T : E → ℝ, Measurable T →
      (∀ s : ℝ, Integrable (fun y => Real.exp (s*T y)) μ ∧
        (∫ y, Real.exp (s*T y) ∂μ) ≤ Real.exp (v*s^2/2)) →
      ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧
        (∫ y, ‖Complex.exp ((T y : ℂ)*Complex.I) - p.eval (T y : ℂ)‖^2 ∂μ) ≤ 1/2) :
    Fintype.card ι ≤ 2 * Nat.choose (finrank ℝ E + d) d := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let X (k : Fin (finrank ℝ E)) (y : E) := ⟪b k,y⟫_ℝ
  let a (i : ι) (k : Fin (finrank ℝ E)) := (2*Real.pi)*⟪ξ i,b k⟫_ℝ
  let T (i : ι) (y : E) := (2*Real.pi)*⟪ξ i,y⟫_ℝ
  have hX (k) (t : ℝ) : Integrable (fun y => Real.exp (t*X k y)) μ := (hmgf (b k) t).1
  have hsum (i : ι) (y : E) : ∑ k, a i k * X k y = T i y := by
    simp only [a, X, T, mul_assoc, ← Finset.mul_sum, b.sum_inner_mul_inner]
  have hT (i : ι) : Measurable (T i) :=
    ((continuous_const : Continuous (fun _ : E => 2*Real.pi)).mul
      (innerSL ℝ (ξ i)).continuous).measurable
  have hvar (i : ι) (s : ℝ) :
      c*(s*(2*Real.pi))^2*‖ξ i‖^2/2 ≤ v*s^2/2 := by
    have hs : ‖ξ i‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) (hr i) 2
    calc
      _ ≤ c*(s*(2*Real.pi))^2*r^2/2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs (mul_nonneg hc (sq_nonneg _))) (by norm_num)
      _ = _ := by rw [hv]; ring
  have hscaled (i : ι) (s : ℝ) :
      Integrable (fun y => Real.exp (s*T i y)) μ ∧
        (∫ y, Real.exp (s*T i y) ∂μ) ≤ Real.exp (v*s^2/2) := by
    obtain ⟨hI,hE⟩ := hmgf (ξ i) (s*(2*Real.pi))
    constructor
    · simpa only [T,mul_assoc] using hI
    · have hE' : (∫ y, Real.exp (s*T i y) ∂μ) ≤
          Real.exp (c*(s*(2*Real.pi))^2*‖ξ i‖^2/2) := by
        simpa only [T,←mul_assoc] using hE
      exact hE'.trans (Real.exp_le_exp.mpr (hvar i s))
  choose p hd herr using (fun i => happrox (T i) (hT i) (hscaled i))
  let P (i : ι) := polynomialOnLinearCoordinates d (p i) (hd i) (a i)
  have herr' (i : ι) :
      (∫ y, ‖(character (ξ i) y : ℂ) - evalCoordinates X (P i) y‖^2 ∂μ) ≤ 1/2 := by
    have hev (y : E) : evalCoordinates X (P i) y = (p i).eval (T i y : ℂ) := by
      dsimp only [P]
      rw [eval_polynomialOnLinearCoordinates, hsum]
    have hchar (y : E) : (character (ξ i) y : ℂ) =
        Complex.exp ((T i y : ℂ)*Complex.I) := rfl
    simpa only [hev,hchar] using herr i
  simpa only [Fintype.card_fin] using translate_count_of_mean_square_polynomials
    K μ hunif ξ hξ hint X hX d P herr'

end HadamardCount.LatticePoints
