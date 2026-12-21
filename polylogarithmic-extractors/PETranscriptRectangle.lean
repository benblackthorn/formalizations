module

public import PEJointCellsTarget
import PEResolution

public section
noncomputable section

/-! # Rank-one predictions for rectangle fibers -/

section

open Classical

namespace PolylogExtractors.Proofs

/-- Reverse the sign at one of the four pairs of membership bits. -/
private def flipped (i : Bool × Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    let s : ℂ := sign (a ∧ b)
    if i = (a, b) then -s else s

private theorem flipped_rank (i : Bool × Bool) : (flipped i).rank ≤ 1 := by
  have factor : flipped i = Matrix.vecMulVec (fun a => flipped i a false)
      (fun b => flipped i false false * flipped i false b) := by
    ext a b
    obtain ⟨u, v⟩ := i
    cases u <;> cases v <;> cases a <;> cases b <;>
      norm_num [flipped, Matrix.vecMulVec_apply, sign]
  rw [factor]
  exact Matrix.rank_vecMulVec_le _ _

private theorem membership_bits : Low (fun a b : Bool => sign (a ∧ b)) 0 := by
  refine ⟨Bool × Bool, inferInstance, fun _ => 1 / 4, flipped,
    fun _ => by norm_num, by norm_num [Fintype.card_prod], flipped_rank, ?_⟩
  intro a b
  -- Only the flip at (a, b) contributes to the error at this entry.
  rw [Finset.sum_eq_single (a, b)]
  · cases a <;> cases b <;> norm_num [flipped, sign]
  · intro i _ hi
    simp [flipped, hi]
  · simp

/-- Pull the two-bit predictor back along the membership maps of each fiber. -/
theorem rectangles : RectangleTranscript := by
  intro n u A fibers i
  have rect : ∃ S T : Set (Word n), ∀ x y, A x y = i ↔ x ∈ S ∧ y ∈ T := fibers i
  obtain ⟨S, T, fiber⟩ := rect
  simpa only [fiber, decide_eq_true_eq] using
    membership_bits.pre (fun x : Word n => decide (x ∈ S)) (fun y : Word n => decide (y ∈ T))

end PolylogExtractors.Proofs

end
