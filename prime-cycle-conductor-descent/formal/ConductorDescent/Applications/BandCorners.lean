module

public import ConductorDescent.Applications.BandIdentity
public import ConductorDescent.Applications.BandDistinct
import ConductorDescent.Applications.RefinementFourier

/-!
# The four polynomials at the selected character

The opposite corners recover the contributions at each end.
The correlation test distinguishes a character for which
the two products cancel but the corners do not.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial BinaryOverlap

variable {U V : Heights} {a b : ℤ} {w : ℕ}
variable {K : Type*} [Field K] {ω : K} {j : ZMod 29}
variable [CharP K 5]

private theorem negative (hc : RowCounts U) : RowCounts (-U) := by
  intro f hf
  simpa only [Pi.neg_apply, Int.emod_zero] using
    hc (fun x => f (-x)) (by rwa [neg_zero])

theorem end_corners (hω : IsPrimitiveRoot ω 29) (h : Band U a w) (j : ZMod 29) :
    corners w (rowPoly ω j U a) (dualPoly ω j U a w) = hat ω j (sameEnd U a w) := by
  have he (d : ℤ) : level (-U) (-d) = level U d := by
    funext i
    simp [level]
  rw [corners, dualPoly, h.coeff, h.coeff, h.neg.coeff, h.neg.coeff, Nat.cast_zero,
    add_zero, add_zero, show -(a + w) + w = -a by omega,
    he, he, sameEnd, Refinement.hat_add, Refinement.hat_cross hω, Refinement.hat_cross hω]
  ac_rfl

theorem selected (hω : IsPrimitiveRoot ω 29)
    (h : Band U a w) (g : Band V b w) (hc : Counts 0 U V)
    (hi : (∃ i, a < U i ∧ U i < a + w) ∨ (∃ i, b < V i ∧ V i < b + w)) :
    ∃ j : ZMod 29, (j = 1 ∨ j = 2) ∧
      Distinct w (rowPoly ω j U a) (rowPoly ω j V b)
        (dualPoly ω j U a w) (dualPoly ω j V b w) := by
  obtain ⟨j, hj, he⟩ := frequency hω h g hc hi
  have hn : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
  have ht := neg_ne_zero.mpr hn
  refine ⟨j, hj, h.pos, h.degree hc.first hω hn, g.degree hc.second hω hn,
    h.neg.degree (negative hc.first) hω ht, g.neg.degree (negative hc.second) hω ht,
    identity hω hn h g hc, ?_⟩
  rwa [end_corners hω h, end_corners hω g]

end ConductorDescent.HeightFactors
