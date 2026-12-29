module

public import BHP8TurnFill

public section

/- A triple records proper coordinates, NOT a signed second rotation.
   Its actual second block carries the sign of the same finite tag. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Sync
open Turn

/-- A transformation of the three real oblique coordinates. -/
abbrev Move := Point → Point

/-- Rotation fixing the first axis with cosine `c` and axis inner product `t`. -/
@[expose] def a (c t : ℝ) := roundA c t c 1 (by ring)

/-- Rotation fixing the second axis with the opposite transverse convention. -/
@[expose] def b (c t : ℝ) : Point ≃ Point where
  toFun := D c t
  invFun := turnD c t c (-1)
  left_inv x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [D,turnD] <;> ring
  right_inv x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [D,turnD] <;> ring

/-- First generator in the block with cosine `-2/3`. -/
abbrev a₁ := a (-2/3) (-1/5)
/-- Second generator in the block with cosine `-2/3`. -/
abbrev b₁ := b (-2/3) (-1/5)
/-- First quarter-turn in the block with axis inner product `1/3`. -/
abbrev a₂ := a 0 (1/3)
/-- Second quarter-turn in the block with axis inner product `1/3`. -/
abbrev b₂ := b 0 (1/3)

theorem cancelL (X : Point ≃ Point) : X.symm ∘ X = id :=
  funext fun z => X.symm_apply_apply z

theorem cancelR (X : Point ≃ Point) : X ∘ X.symm = id :=
  funext fun z => X.apply_symm_apply z

end Butson.EightMoment.Rotation.Circles.Sync
