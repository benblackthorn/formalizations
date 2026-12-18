module

public import ConductorDescent.Applications.TwinIdentity
public import ConductorDescent.Applications.TwinWeights
import Mathlib.Tactic.Abel

/-!
# The outer skew after reflecting the second word

The outer masks on each row fill the complement of the
two common masks. Their pooled skew says that this union
has zero skew with the sum of the two chosen outer masks.
-/

public section

namespace ConductorDescent.Twin

open Progression (Coeffs)

open Triples

/-- Difference between the two directed correlations at the same lag. -/
@[expose]
def delta (x y : Coeffs) (t : ZMod 29) := corr x y t - corr y x t

theorem corr_one (x : Coeffs) (t : ZMod 29) : corr 1 x t = ∑ i, x i := by
  simpa only [corr, Pi.one_apply, one_mul, Equiv.coe_addRight] using
    Equiv.sum_comp (Equiv.addRight t) x

theorem corr_sub (x y z : Coeffs) (t : ZMod 29) :
    corr (x - y) z t = corr x z t - corr y z t := by
  simp only [corr, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem corr_sub_right (x y z : Coeffs) (t : ZMod 29) :
    corr x (y - z) t = corr x y t - corr x z t := by
  simp only [corr, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem corr_add (x y z : Coeffs) (t : ZMod 29) :
    corr (x + y) z t = corr x z t + corr y z t := by
  simp only [corr, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem corr_add_right (x y z : Coeffs) (t : ZMod 29) :
    corr x (y + z) t = corr x y t + corr x z t := by
  simp only [corr, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem outer (x y : Coeffs) (t : ZMod 29) : delta x (1 - y - x) t = delta y x t := by
  rw [delta, delta, corr_sub_right, corr_sub_right, corr_sub, corr_sub,
    ← opposite 1 x, corr_one, corr_one]
  abel

variable {A X D W : Part}

theorem from_skew (ha : Disjoint A X) (hd : Disjoint (A ∪ X) D) (hw : Disjoint (A ∪ X) W)
    (h₁ : D.card = 4) (h₂ : W.card = 5)
    (h : ∀ t, delta (ink D) (1 - (ink A + ink X) - ink D) t +
      delta (ink W) (1 - (ink A + ink X) - ink W) t = 0) :
    Placed (A ∪ X) (single D W) (D ∩ W) := by
  obtain ⟨h₃, h₄, h₅⟩ := weighted_disjoint hd hw
  refine ⟨h₃, h₄, h₅, (signs_size h₁ h₂).1, fun t => ?_⟩
  have hs := h t
  rw [outer, outer, delta, delta] at hs
  change corr (ink (A ∪ X)) (weight (single D W) (D ∩ W)) t =
    corr (ink (A ∪ X)) (weight (single D W) (D ∩ W)) (-t)
  rw [weighted, ink_union ha, opposite, corr_add_right, corr_add (ink D) (ink W)]
  rw [sub_add_sub_comm] at hs
  exact sub_eq_zero.mp hs

end ConductorDescent.Twin
