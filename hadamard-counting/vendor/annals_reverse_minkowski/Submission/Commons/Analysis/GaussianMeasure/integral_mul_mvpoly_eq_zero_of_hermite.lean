-- Modified for the Hadamard counting supplement. See PROVENANCE.md for the edits.
-- Modified for the Hadamard counting supplement to share equivalent definitions and lemmas.
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Submission.Commons.Analysis.GaussianMeasure.hermite_multivariate_span

@[expose] public section

open MeasureTheory MvPolynomial
open scoped BigOperators ENNReal

noncomputable section

namespace Commons.Analysis.GaussianMeasure

private lemma eval_hermPoly {m : ℕ} (β : Fin m → ℕ) (x : Fin m → ℝ) :
    MvPolynomial.eval x (hermMulti β)
      = ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (β i)) := by
  unfold hermMulti hermTerm
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [eval_aeval_X, aeval_hermR_real]

private lemma integrable_mul_herm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hint : ∀ P : MvPolynomial (Fin n) ℝ, MeasureTheory.Integrable
      (fun x => f x * MvPolynomial.eval (fun i => x.ofLp i) P)
      (MeasureTheory.volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)))))
    (β : Fin n → ℕ) :
    MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        f x * ∏ i, Polynomial.aeval (x.ofLp i) (Polynomial.hermite (β i)))
      (MeasureTheory.volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)))) := by
  have h := hint (hermMulti β)
  rw [show (fun x : EuclideanSpace ℝ (Fin n) =>
        f x * MvPolynomial.eval (fun i => x.ofLp i) (hermMulti β))
      = (fun x : EuclideanSpace ℝ (Fin n) =>
        f x * ∏ i, Polynomial.aeval (x.ofLp i) (Polynomial.hermite (β i))) from by
    funext x
    rw [eval_hermPoly]] at h
  exact h

theorem integral_mul_mvpoly_eq_zero_of_hermite {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hint : ∀ P : MvPolynomial (Fin n) ℝ, MeasureTheory.Integrable
      (fun x => f x * MvPolynomial.eval (fun i => x.ofLp i) P)
      (MeasureTheory.volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)))))
    (h : ∀ α : Fin n → ℕ, ∫ x, f x * (∏ i, Polynomial.aeval (x.ofLp i) (Polynomial.hermite (α i)))
      ∂(MeasureTheory.volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)))) = 0) :
    ∀ P : MvPolynomial (Fin n) ℝ, ∫ x, f x * MvPolynomial.eval (fun i => x.ofLp i) P
      ∂(MeasureTheory.volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)))) = 0 := by
  intro P
  obtain ⟨c, hc⟩ := hermite_multivariate_span (m := n) (d := P.totalDegree)
    (fun y : Fin n → ℝ => MvPolynomial.eval y P) ⟨P, fun y => rfl, le_rfl⟩
  set μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    MeasureTheory.volume.withDensity
      (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2))) with hμ
  have key : ∀ x : EuclideanSpace ℝ (Fin n),
      f x * MvPolynomial.eval (fun i => x.ofLp i) P
        = ∑ α : Fin n → Fin (P.totalDegree + 1),
            c α * (f x * ∏ i,
              Polynomial.aeval (x.ofLp i) (Polynomial.hermite ((α i : ℕ)))) := by
    intro x
    rw [hc (fun i => x.ofLp i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    ring
  have hintG : ∀ α : Fin n → Fin (P.totalDegree + 1),
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin n) =>
          f x * ∏ i, Polynomial.aeval (x.ofLp i) (Polynomial.hermite ((α i : ℕ)))) μ := by
    intro α
    rw [hμ]
    exact integrable_mul_herm f hint (fun i => (α i : ℕ))
  have hint_int : ∀ α : Fin n → Fin (P.totalDegree + 1),
      ∫ x, f x * ∏ i, Polynomial.aeval (x.ofLp i) (Polynomial.hermite ((α i : ℕ))) ∂μ = 0 := by
    intro α
    have hh := h (fun i => (α i : ℕ))
    rw [hμ]
    exact hh
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall key)]
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun α _ => (hintG α).const_mul (c α))]
  rw [Finset.sum_congr rfl (fun α _ => MeasureTheory.integral_const_mul (c α) _)]
  rw [Finset.sum_congr rfl (fun α _ => by rw [hint_int α])]
  simp

end Commons.Analysis.GaussianMeasure
