module

public import WalshRank

/-! # Rank bounds on one-bit inputs -/

public section
noncomputable section
open Classical

namespace WalshRank.Gates.Examples

/-- Every matrix indexed by one-bit words has rank at most two. -/
theorem matrix_rank_le_two (M : CM 1) : M.rank ≤ 2 := by
  simpa using M.rank_le_card_width

/-- A single sample suffices for any one-bit table at rank two. -/
theorem exact_prank (f : Table 1) {ε : ℝ} (hε : 0 ≤ ε) : PRank f 2 ε := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => liftTable f, fun _ => zero_le_one,
    by simp, fun _ => matrix_rank_le_two _, ?_⟩
  intro x y
  simpa [liftTable] using hε

end WalshRank.Gates.Examples
