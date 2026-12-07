/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.Taylor
public import HadamardCount.LatticePoints.Gaussian.CharacterCount

/-!
# Taylor polynomials of a character, and subgaussian measures

`characterTaylorPolynomial d a` is the Taylor polynomial of total degree at most `d` of
`e^{i∑_k a_k x_k}`, a polynomial in the coordinates. Evaluated at `X`, it is
`taylorCharacter (d + 1)` at the phase `∑_k a_k X_k`. `SubgaussianMeasure μ c` says that
`E[e^{t⟨u, Y⟩}] ≤ e^{ct²‖u‖²/2}` for every direction `u` and real `t`.
-/

public section

noncomputable section
open MeasureTheory Module
open scoped BigOperators InnerProductSpace

namespace HadamardCount.LatticePoints

section Polynomial

variable {σ : Type*} [Fintype σ]

/-- The homogeneous linear polynomial `∑_k (i a_k) X_k` whose exponential is the character. -/
@[expose]
def imaginaryLinearPolynomial (a : σ → ℝ) : MvPolynomial σ ℂ :=
  ∑ k, (((a k : ℂ)*Complex.I) : ℂ) • MvPolynomial.X k

theorem imaginaryLinearPolynomial_degree (a : σ → ℝ) :
    (imaginaryLinearPolynomial a).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X k).le

/-- The Taylor polynomial of total degree at most `d` of `e^{i∑_k a_k x_k}`. -/
@[expose]
def characterTaylorPolynomial (d : ℕ) (a : σ → ℝ) :
    MvPolynomial.restrictTotalDegree σ ℂ d := by
  let L := imaginaryLinearPolynomial a
  refine ⟨∑ j ∈ Finset.range (d+1), ((j.factorial : ℂ)⁻¹) • L^j, ?_⟩
  apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_pow _ _).trans
  calc j * L.totalDegree ≤ j * 1 := Nat.mul_le_mul_left j (imaginaryLinearPolynomial_degree a)
    _ ≤ d := by simpa only [Nat.mul_one] using Nat.le_of_lt_succ (Finset.mem_range.mp hj)

lemma eval_characterTaylorPolynomial {Ω : Type*} (X : σ → Ω → ℝ) (y : Ω)
    (d : ℕ) (a : σ → ℝ) : evalCoordinates X (characterTaylorPolynomial d a) y =
      taylorCharacter (d+1) (∑ k, a k * X k y) := by
  have hL : evalCoordinates X (imaginaryLinearPolynomial a) y = (↑(∑ k,
    a k * X k y):ℂ)*Complex.I := by
    simp only [evalCoordinates, imaginaryLinearPolynomial, map_sum, MvPolynomial.smul_eval,
      MvPolynomial.eval_X, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change MvPolynomial.eval (fun k => (X k y : ℂ))
    (∑ j ∈ Finset.range (d+1), (j.factorial : ℂ)⁻¹ • (imaginaryLinearPolynomial a)^j) =
    taylorCharacter (d+1) _
  simp only [map_sum, MvPolynomial.smul_eval, map_pow, taylorCharacter]
  change MvPolynomial.eval (fun k => (X k y : ℂ)) (imaginaryLinearPolynomial a) = _ at hL
  rw [hL]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end Polynomial

/-- For every `u` and real `t`, `e^{t⟨u, y⟩}` is integrable and its integral is at most
`e^{ct²‖u‖²/2}`. -/
@[expose]
def SubgaussianMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (c : ℝ) : Prop :=
  ∀ (u : E) (t : ℝ), Integrable (fun y => Real.exp (t * ⟪u,y⟫_ℝ)) μ ∧
    (∫ y, Real.exp (t * ⟪u,y⟫_ℝ) ∂μ) ≤ Real.exp (c*t^2*‖u‖^2/2)

end HadamardCount.LatticePoints
