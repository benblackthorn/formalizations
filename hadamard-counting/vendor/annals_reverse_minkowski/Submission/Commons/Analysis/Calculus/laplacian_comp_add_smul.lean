/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.InnerProductSpace.Laplacian

@[expose] public section

/-!
# Diagonal second-derivative chain rule

Let `L : G →L[ℝ] E` be a continuous linear map between real normed spaces,
and let `u : E → ℝ` be `C²` at `L y`. The second iterated derivative of
`u ∘ L` at `y` on `![w, w]` is the second iterated derivative of `u`
at `L y` on `![L w, L w]`.
-/

open scoped RealInnerProductSpace InnerProductSpace

namespace Commons.Analysis.Calculus

/-- **Second-order chain rule for composition with a continuous linear map.**

If `u : E → ℝ` is `C²` at `L y` and `L : G →L[ℝ] E` is a continuous linear map, then the second
iterated derivative of `u ∘ L` at `y`, evaluated on the diagonal `![w, w]`, is the second iterated
derivative of `u` at `L y` evaluated on `![L w, L w]`. -/
theorem iteratedFDeriv_two_comp_clm {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} (L : G →L[ℝ] E) (y : G) (w : G)
    (hu : ContDiffAt ℝ 2 u (L y)) :
    (iteratedFDeriv ℝ 2 (u ∘ L) y) ![w, w] = (iteratedFDeriv ℝ 2 u (L y)) ![L w, L w] := by
  obtain ⟨U, hUo, hyU, huU⟩ := hu.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at huU
  have hcomp := L.iteratedFDerivWithin_comp_right (s := U) huU hUo.uniqueDiffOn
      (hUo.preimage L.continuous).uniqueDiffOn hyU (i := 2) le_rfl
  have h1 : iteratedFDerivWithin ℝ 2 (u ∘ L) (L ⁻¹' U) y = iteratedFDeriv ℝ 2 (u ∘ L) y :=
    (iteratedFDerivWithin_of_isOpen (f := u ∘ L) 2 (hUo.preimage L.continuous)) hyU
  have h2 : iteratedFDerivWithin ℝ 2 u U (L y) = iteratedFDeriv ℝ 2 u (L y) :=
    (iteratedFDerivWithin_of_isOpen (f := u) 2 hUo) hyU
  rw [h1, h2] at hcomp
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp



end Commons.Analysis.Calculus
