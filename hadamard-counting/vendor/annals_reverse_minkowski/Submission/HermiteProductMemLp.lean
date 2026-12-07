-- Modified for the Hadamard counting supplement. Define the Hermite product used by the L² and Gaussian chaos arguments.
-- Modified for the Hadamard counting supplement. Use the polynomial evaluation composition law directly.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib
public import Submission.MvPolyMemLp

@[expose] public section

namespace Submission.GaussianChaos

/-- The multivariate Hermite polynomial `∏ᵢ H_{αᵢ}(xᵢ)`. -/
noncomputable def herm {N : ℕ} (α : Fin N → ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ i, Polynomial.aeval (x.ofLp i) (Polynomial.hermite (α i))

end Submission.GaussianChaos

namespace Commons.Analysis.GaussianMeasure

open Polynomial MvPolynomial

/-- Coercing an integer Hermite polynomial to a real polynomial does not change its evaluation. -/
private lemma aeval_hermite_map (a : ℝ) (k : ℕ) :
    Polynomial.aeval a (Polynomial.hermite k)
      = Polynomial.aeval a ((Polynomial.hermite k).map (Int.castRingHom ℝ)) :=
  Polynomial.aeval_eq_aeval_map (S := ℝ) (T := ℝ) (φ := Int.castRingHom ℝ)
    (Subsingleton.elim _ _) (Polynomial.hermite k) a

theorem memLp_hermite_product {N : ℕ} (α : Fin N → ℕ) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin N) =>
      ∏ i, Polynomial.aeval (x.ofLp i) (Polynomial.hermite (α i))) 2
      (MeasureTheory.volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin N) => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)))) := by
  -- Package the product of Hermite factors as a single multivariate polynomial.
  set P : MvPolynomial (Fin N) ℝ :=
    ∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)
      ((Polynomial.hermite (α i)).map (Int.castRingHom ℝ)) with hP
  have hfun : (fun x : EuclideanSpace ℝ (Fin N) =>
        ∏ i, Polynomial.aeval (x.ofLp i) (Polynomial.hermite (α i)))
      = fun x : EuclideanSpace ℝ (Fin N) =>
        MvPolynomial.eval (fun i => x.ofLp i) P := by
    funext x
    rw [hP, MvPolynomial.eval_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← MvPolynomial.aeval_eq_eval, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    exact aeval_hermite_map (x.ofLp i) (α i)
  rw [hfun]
  exact memLp_mvpoly_withDensity_exp_neg_sq_half P

end Commons.Analysis.GaussianMeasure
