/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
import HadamardCount.Sharpness.BlockFamilies
import HadamardCount.GramMatrix.HadamardMatrix
import Mathlib.Data.Set.Card

/-!
# Sets of realizations in Proposition 4.1

The set of sign realizations `[F | PA]` of a Gram matrix in Proposition 4.1(1) is finite,
and a finite subset of a set of realizations bounds its size from below, for both
parts.
-/

public section

namespace HadamardCount.Sharpness

open Matrix
open scoped BigOperators

theorem signBlockRealizations_finite {n b m r : ℕ} (hcols : b+m=n)
    (F : Matrix (Fin n) (Fin b) ℤ) (p : Fin n → Fin r)
    (G : Matrix (Fin n) (Fin n) ℤ) :
    (signBlockRealizations hcols F p G).Finite := by
  apply ((Finset.finite_toSet (signMatrixFinset r m)).image (signBlock hcols F p)).subset
  rintro H ⟨_, A, hA, rfl⟩
  exact ⟨A, mem_signMatrixFinset.mpr hA, rfl⟩

/-- The size of a finite subset is a lower bound on the number of sign realizations
`[F | PA]` of `G`. -/
theorem card_le_signBlockRealizations_ncard {n b m r : ℕ} (hcols : b+m=n)
    (F : Matrix (Fin n) (Fin b) ℤ) (p : Fin n → Fin r)
    (G : Matrix (Fin n) (Fin n) ℤ)
    (T : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hT : ∀ H ∈ T, H ∈ signBlockRealizations hcols F p G) :
    T.card ≤ (signBlockRealizations hcols F p G).ncard := by
  rw [← Set.ncard_coe_finset T]
  exact Set.ncard_le_ncard hT (signBlockRealizations_finite hcols F p G)

/-- The size of a finite set of realizations of `G` is a lower bound on the number of
realizations of `G`. -/
theorem card_le_realizations_ncard {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (T : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hT : ∀ H ∈ T, rowGram H = G) :
    T.card ≤ (realizations n n G).ncard := by
  rw [← Set.ncard_coe_finset T]
  exact Set.ncard_le_ncard hT (Counting.realizations_finite n n G)

end HadamardCount.Sharpness
