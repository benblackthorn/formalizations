-- Modified for the Hadamard counting supplement to share the diagonal change of variables.
/- Modified for Lean 4.36.0 and the Lean module system. -/
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

namespace Commons.Analysis.GaussianMeasure

open MeasureTheory
open scoped Real BigOperators

variable {n : ℕ}

/-- The diagonal scaling map `D_u y = WithLp.toLp 2 (fun i => exp (u i) * y i)`. -/
noncomputable def diagMap (u : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun x => WithLp.toLp 2 (fun i => Real.exp (u i) * x i)

/-- Diagonal scaling with positive entries is injective. -/
lemma diagMap_injective {n : ℕ} (u : Fin n → ℝ) : Function.Injective (diagMap u) := by
  intro x y h
  apply WithLp.ofLp_injective 2
  funext i
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp i) h
  exact mul_left_cancel₀ (Real.exp_ne_zero (u i)) hi

/-- The squared norm after diagonal scaling is the sum of squared scaled coordinates. -/
lemma norm_diagMap_sq (u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖diagMap u x‖ ^ 2 = ∑ i, (Real.exp (u i) * x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl


/-- Change of variables under diagonal scaling for any real integrand. -/
theorem integral_diag_image_gen {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : MeasurableSet K) (u : Fin n → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x in diagMap u '' K, g x) = ∫ y in K, Real.exp (∑ i, u i) * g (diagMap u y) := by
  classical
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let L' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun i => (LinearMap.mulLeft ℝ (Real.exp (u i))).comp (LinearMap.proj i))
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (e.symm : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (L'.comp (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ)))
  have hL : ∀ x : EuclideanSpace ℝ (Fin n), L x = diagMap u x := by
    intro x
    have h1 : e x = (fun i => x i) := by
      ext i
      show (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) x i = x i
      simp [WithLp.linearEquiv_apply]
    have h2 : ∀ v : Fin n → ℝ, e.symm v = WithLp.toLp 2 v := by
      intro v
      apply WithLp.ofLp_injective 2
      show ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm v).ofLp = v
      simp [WithLp.linearEquiv_symm_apply]
    show e.symm (L' (e x)) = diagMap u x
    rw [h2, h1]
    rfl
  have hdet : LinearMap.det L = Real.exp (∑ i, u i) := by
    have hdet' : LinearMap.det L' = Real.exp (∑ i, u i) := by
      rw [LinearMap.det_pi, Real.exp_sum]
      simp
    rw [← hdet']
    exact LinearMap.det_conj L' e.symm
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := L.toContinuousLinearMap
  have hA : (⇑A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ⇑L :=
    LinearMap.coe_toContinuousLinearMap' (f := L)
  have hAD : ⇑A = diagMap u := by
    funext x
    rw [congrFun hA x]
    exact hL x
  have hAdet : A.det = Real.exp (∑ i, u i) := by
    rw [show A.det = LinearMap.det L from LinearMap.det_toContinuousLinearMap (f := L), hdet]
  have hInj : Set.InjOn (diagMap u) K := (diagMap_injective u).injOn
  have hf' : ∀ x ∈ K, HasFDerivWithinAt (diagMap u) A K x := by
    intro x _
    have h := A.hasFDerivAt (x := x)
    rw [hAD] at h
    exact h.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hK hf' hInj g]
  apply setIntegral_congr_fun hK
  intro y _
  beta_reduce
  rw [hAdet, abs_of_pos (Real.exp_pos _), smul_eq_mul]

/-- Change of variables for a diagonal positive linear map applied to a measurable set `K`:
`∫_{D_u K} exp(-π‖x‖²) dx = ∫_K exp(∑ᵢ uᵢ) · exp(-π ‖D_u y‖²) dy`,
where `D_u y = WithLp.toLp 2 (fun i => exp (u i) * y i)`.
Equivalently the right-hand side is `∫_K exp(∑ᵢ uᵢ) · exp(-π ∑ᵢ (exp (uᵢ) * yᵢ)²) dy`. -/
theorem integral_diag_image {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : MeasurableSet K) (u : Fin n → ℝ) :
    (∫ x in (fun x : EuclideanSpace ℝ (Fin n) =>
        WithLp.toLp 2 (fun i => Real.exp (u i) * x i)) '' K,
        Real.exp (-Real.pi * ‖x‖ ^ 2))
      = ∫ y in K, Real.exp (∑ i, u i) *
          Real.exp (-Real.pi * ∑ i, (Real.exp (u i) * y i) ^ 2) := by
  change (∫ x in diagMap u '' K, Real.exp (-Real.pi * ‖x‖ ^ 2)) = _
  rw [integral_diag_image_gen K hK u (fun x => Real.exp (-Real.pi * ‖x‖ ^ 2))]
  apply setIntegral_congr_fun hK
  intro y _
  beta_reduce
  rw [norm_diagMap_sq]

end Commons.Analysis.GaussianMeasure
