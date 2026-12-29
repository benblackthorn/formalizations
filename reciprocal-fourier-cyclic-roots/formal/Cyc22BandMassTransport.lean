module

public import Cyc22SquareFullCounts
public import Cyc22SquareNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Ordered mass, removal of zero summands and change of root. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators Classical
open Legendre.Kary.Signed.Laurent.FourierNewton

namespace WeightReadback

/-- A rank cannot exceed the number of physical rows. -/
theorem site_nonneg (q : C22ProjectiveRoot) (p : Masks) :
    0 ≤ loss q (sites p) := by
  rw [loss_sites q p]
  have hr : (c22OrderedFourierMinor q p.1 p.2).rank ≤ p.1.card := by
    simpa using (c22OrderedFourierMinor q p.1 p.2).rank_le_card_height
  exact sub_nonneg.mpr (Int.ofNat_le.mpr hr)

/-- The strict filter discards only zero weights among fitting pairs. -/
theorem omitted_zero (q : C22ProjectiveRoot) (p : Masks)
    (h : ¬ 0 < loss q (sites p)) : loss q (sites p) = 0 :=
  le_antisymm (le_of_not_gt h) (site_nonneg q p)

/-- No weight or representative convention occurs on the right. -/
theorem ordered_fits (q : C22ProjectiveRoot) (m n : ℕ) :
    (∑ p ∈ positiveSites q m n, loss q (sites p)) =
      ∑ p ∈ shape m n, if Fits p then loss q (sites p) else 0 := by
  unfold positiveSites
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases hf : Fits p
  · by_cases hl : 0 < loss q (sites p)
    · simp [hl]
    · simp [omitted_zero q p hl]
  · simp [hf]

end WeightReadback

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
