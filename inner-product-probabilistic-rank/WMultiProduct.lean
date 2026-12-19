module

public import WalshRank

import WBoost
import WMultiLevels
import WMultiMoments
import WMultiRank
import WMultiSuccess

/-! # A single error budget for a product of predictions -/

public section
noncomputable section
open Classical

namespace WalshRank.Product

/-- Truncation by total level makes the number of predictions and the
target error exponent enter additively in the logarithm of the rank. -/
theorem product_rank : ProductRank := by
  intro n r k I _ f hr hf hpr
  let R := Fintype.card I + k
  choose Ω inst p M hp hs hM he using
    fun i => sample_levels R (f i) hr (hf i) (hpr i) amplify
  refine ⟨(∀ i, Ω i), inferInstance, fun w => ∏ i, p i (w i),
    fun w => estimate (fun i => M i (w i)), ?_, ?_, ?_, ?_⟩
  · exact fun w => Finset.prod_nonneg fun i _ => hp i _
  · rw [← Fintype.prod_sum p]
    simp [hs]
  · intro w
    rw [show 2 * Fintype.card I + k = Fintype.card I + R by unfold R; omega]
    exact rank_estimate _ hr fun i j => hM i (w i) j
  intro x y
  let J := fun i (w : Ω i) => lastFailure (R := R) fun j => M i w j x y ≠ (f i x y : ℂ)
  have hi (i : I) : (∑ w, p i w * (2:ℝ) ^ (J i w)) ≤ 2 := by
    apply failure_moment _ (hp i) (hs i) _ _ (level_sum R)
    intro j
    refine le_trans ?_ (he i x y j)
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h : M i w j x y = (f i x y : ℂ) <;> simp [h]
  refine le_trans ?_ (over_budget p hp J hi k)
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h : Fintype.card I + k < ∑ i, J i (w i)
  · rw [ite_eq_left h]
    split
    · exact Finset.prod_nonneg fun i _ => hp i _
    · exact le_rfl
  · have hgood := estimate_correct (fun i => M i (w i)) f x y (le_of_not_gt h)
    rw [ite_eq_right h, ite_eq_left hgood]

end WalshRank.Product
