module

public import WalshRank

import WVote
import WGWeights

/-! # A rank-one predictor in every dimension -/

public section
noncomputable section
open Classical

namespace WalshRank.Examples

/-- The full matrix of ones on binary words has ordinary complex rank one. -/
theorem ones_rank (n : ℕ) : (Matrix.of (fun _ _ => 1) : CM n).rank = 1 := by
  let ones : CM n := Matrix.of fun _ _ => 1
  change ones.rank = 1
  refine le_antisymm (rank_const_le 1) ?_
  let i : Fin 1 → Word n := fun _ => 0
  have hsub : ones.submatrix i i = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext j k
    rw [Subsingleton.elim j k]
    simp [ones]
  have hle := ones.rank_submatrix_le i i
  rwa [hsub, Matrix.rank_one, Fintype.card_fin] at hle

/-- Every binary word space contains the zero word, so the all-ones matrix is nonzero. -/
theorem ones_nonzero (n : ℕ) : (Matrix.of (fun _ _ => 1) : CM n) ≠ 0 := by
  intro h
  have hr := ones_rank n
  simp [h] at hr

/-- The constant-one table meets the rank-one error bound of one third by exact evaluation. -/
theorem constant_one_input (n : ℕ) :
    IsSign (fun _ _ : Word n => 1) ∧ PRank (fun _ _ : Word n => 1) 1 (1 / 3) :=
  Gates.prank_const_one le_rfl

end WalshRank.Examples
