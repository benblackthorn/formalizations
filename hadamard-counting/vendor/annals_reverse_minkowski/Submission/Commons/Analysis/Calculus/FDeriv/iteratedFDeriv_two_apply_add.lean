-- Modified for the Hadamard counting supplement to share the squared-norm derivative lemmas.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace Commons.Analysis.Calculus.FDeriv

open scoped Topology in
theorem iteratedFDeriv_two_apply_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x a b : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (iteratedFDeriv ℝ 2 (f + g) x) ![a, b]
      = (iteratedFDeriv ℝ 2 f x) ![a, b] + (iteratedFDeriv ℝ 2 g x) ![a, b] := by
  rw [iteratedFDeriv_add_apply hf hg, add_apply]

end Commons.Analysis.Calculus.FDeriv

namespace Commons.Analysis.Asymptotics

open scoped ContDiff InnerProductSpace

/-- The second derivative of the squared norm, as a quadratic form. -/
lemma fderiv2_norm_sq_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x v : E) :
    fderiv ℝ (fderiv ℝ (fun x : E => ‖x‖ ^ 2)) x v v = 2 * ‖v‖ ^ 2 := by
  rw [fderiv_norm_sq]
  have key : fderiv ℝ (2 • ⇑(innerSL ℝ)) x = (2:ℝ) • (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)) := by
    rw [show (2 • ⇑(innerSL ℝ) : E → (E →L[ℝ] ℝ))
          = ⇑((2:ℝ) • (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ))) from by
      ext y; simp [smul_apply]]
    exact ContinuousLinearMap.fderiv _
  rw [key]
  simp only [smul_apply, smul_eq_mul]
  have hv : ((innerSL ℝ) v) v = ‖v‖ ^ 2 := by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [hv]

/-- Second derivative of `‖x‖ ^ 2` in quadratic-form form, via `iteratedFDeriv`. -/
lemma iteratedFDeriv_two_norm_sq_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) :
    iteratedFDeriv ℝ 2 (fun x : E => ‖x‖ ^ 2) x ![v, v] = 2 * ‖v‖ ^ 2 := by
  rw [← fderiv2_norm_sq_apply E x v]
  exact iteratedFDeriv_two_apply (fun x : E => ‖x‖ ^ 2) x ![v, v]

/-- Second derivative of `c * ‖x‖ ^ 2` in quadratic-form form. -/
lemma iteratedFDeriv_two_mul_norm_sq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (x v : E) :
    iteratedFDeriv ℝ 2 (fun x : E => c * ‖x‖ ^ 2) x ![v, v] = 2 * c * ‖v‖ ^ 2 := by
  have hcd : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun x : E => ‖x‖ ^ 2) x :=
    (ContDiff.norm_sq ℝ (contDiff_id (𝕜 := ℝ))).contDiffAt
  have hfun : (fun x : E => c * ‖x‖ ^ 2) = c • (fun x : E => ‖x‖ ^ 2) := by
    funext y; simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun, iteratedFDeriv_const_smul_apply (i := 2) (a := c) hcd]
  simp only [smul_apply, smul_eq_mul, iteratedFDeriv_two_norm_sq_apply]
  ring

end Commons.Analysis.Asymptotics
