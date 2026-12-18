module

public import ConductorDescent.Applications.UnequalFrame
import Mathlib.Tactic.Abel

/-!
# Exchanging the two equal-sized masks

When both masks at two have five sites, exchange them and
negate the signs in the opposite order. The sign law at each
lag follows from the old law at its negative.
-/

public section

namespace ConductorDescent.SharedSigns

open Triples

open Progression (Coeffs)
open Unequal (Frame action)
open Twin (Signs corr norm)

variable {A X Z : Part} {u v : Coeffs}

private theorem reverse_signs {S : Part} (h : Signs S u) : Signs S (-u) := by
  constructor
  · intro i hi
    rcases h.sign i hi with he | he <;> simp [he]
  intro i hi
  simp [h.outside i hi]

private theorem reverse_action (A B : Part) (u : Coeffs) (t : ZMod 29) :
    action B A (-u) t = action A B u (-t) := by
  rw [action, action, Twin.opposite, Twin.opposite]
  simp only [corr, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
  abel

theorem exchange (h : Frame A X Z u v) (hx : X.card = 5) : Frame A Z X (-v) (-u) := by
  refine ⟨h.anchor, .inl h.right, hx, h.second, h.first, Ne.symm h.unequal, ?_, ?_⟩
  · intro t
    have hs := h.skew t
    simp only [Twin.delta, Twin.corr_sub, Twin.corr_sub_right] at hs ⊢
    rw [← neg_zero, ← hs]
    abel
  refine ⟨?_, ?_, reverse_signs h.test.second, reverse_signs h.test.first, ?_⟩
  · rw [h.test.other, hx]
  · rw [h.test.nineteen, h.right]
  refine ⟨?_, ?_, fun t => ?_⟩
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, h.test.law.right]
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, h.test.law.left, neg_neg]
  have even (w : Coeffs) : norm w (-t) = norm w t := Twin.opposite w w t
  rw [reverse_action, reverse_action, add_comm (action _ _ _ _), h.test.law.equation,
    even, even, even]
  abel

end ConductorDescent.SharedSigns
