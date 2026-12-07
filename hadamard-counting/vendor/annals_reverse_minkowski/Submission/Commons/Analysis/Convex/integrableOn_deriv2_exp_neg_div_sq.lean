-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Submission.Commons.Analysis.Convex.integrableOn_deriv2_exp_neg_div_sq_Ici

@[expose] public section

namespace Commons.Analysis.Convex

open MeasureTheory Set Filter
open scoped Real Topology

/-- Improper integrability at `-∞` of `V'' e^{-V} / (V')²` when `V` is convex, `C²` and
`V' ≤ -c < 0` on the half-line. -/
theorem integrableOn_deriv2_exp_neg_div_sq (V : ℝ → ℝ) (hV : ContDiff ℝ 2 V)
    (hVc : ConvexOn ℝ Set.univ V) {a c : ℝ} (hc : 0 < c)
    (hVa : ∀ x, x ≤ a → deriv V x ≤ -c) :
    IntegrableOn (fun x => deriv (deriv V) x * Real.exp (-(V x)) / (deriv V x) ^ 2)
      (Set.Iic a) volume := by
  let W : ℝ → ℝ := fun x => V (-x)
  have hW : ContDiff ℝ 2 W := hV.comp contDiff_id.neg
  have hWc : ConvexOn ℝ Set.univ W := by
    simpa [W, Function.comp_def] using hVc.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hdW : deriv W = fun x => -deriv V (-x) := funext fun x => deriv_comp_neg V x
  have hddW (x : ℝ) : deriv (deriv W) x = deriv (deriv V) (-x) := by
    rw [hdW]
    change deriv (-(fun y => deriv V (-y))) x = _
    rw [deriv.neg, deriv_comp_neg, neg_neg]
  have hi := integrableOn_deriv2_exp_neg_div_sq_Ici W hW hWc (b := -a) hc
    (fun x hx => by
      rw [hdW]
      linarith [hVa (-x) (by linarith)])
  have hreflect :
      (fun x => deriv (deriv W) x * Real.exp (-(W x)) / (deriv W x) ^ 2) =
        (fun x => deriv (deriv V) x * Real.exp (-(V x)) / (deriv V x) ^ 2) ∘ Neg.neg := by
    funext x
    rw [hddW, hdW]
    simp [W]
  rw [hreflect] at hi
  have hneg : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg _
  have hf := (hneg.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hi
  have hset : Neg.neg ⁻¹' Set.Ici (-a) = Set.Iic a := by
    ext x
    simp
  rw [hset] at hf
  simpa [Function.comp_def] using hf

end Commons.Analysis.Convex
