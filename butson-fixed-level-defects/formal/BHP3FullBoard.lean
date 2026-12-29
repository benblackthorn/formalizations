module

public import BHP3FullFrame
public import Mathlib.Data.Matrix.Mul

public section

/- Candidate block-diagonal operators. No assertion of completeness
is used to verify their products or recover the two components. -/
namespace BHP3Rect.Full
open Spectrum.Listed Paired

/-- Matrices on the 19 independent gauge coordinates. -/
abbrev Panel := Matrix Marker Marker ℂ
/-- Linear endomorphisms of the 81 centered coordinates. -/
abbrev RowMap := Vec →ₗ[ℂ] Vec

/-- Block-diagonal action of a gauge matrix and a centered endomorphism. -/
@[expose] noncomputable def board (D : Panel) (T : RowMap) : Screen →ₗ[ℂ] Screen where
  toFun f := splitAt (D.mulVec (high f)) (T (low f))
  map_add' f g := by
    apply equal_parts
    · exact Matrix.mulVec_add D (high f) (high g)
    · exact map_add T (low f) (low g)
  map_smul' c f := by
    apply equal_parts
    · exact Matrix.mulVec_smul D c (high f)
    · exact map_smul T c (low f)

theorem board_high (D : Panel) (T : RowMap) (x : Screen) :
    high (board D T x) = D.mulVec (high x) := rfl

theorem board_low (D : Panel) (T : RowMap) (x : Screen) :
    low (board D T x) = T (low x) := rfl

theorem board_add (D E : Panel) (T U : RowMap) :
    board (D+E) (T+U) = board D T + board E U := by
  apply LinearMap.ext
  intro x
  apply equal_parts
  · exact Matrix.add_mulVec D E (high x)
  · rfl

theorem board_scale (c : ℂ) (D : Panel) (T : RowMap) :
    board (c • D) (c • T) = c • board D T := by
  apply LinearMap.ext
  intro x
  apply equal_parts
  · change (c • D).mulVec (high x) = c • D.mulVec (high x)
    rw [Matrix.smul_mulVec]
  · rfl

theorem board_injective {D E : Panel} {T U : RowMap}
    (h : board D T = board E U) : D = E ∧ T = U := by
  constructor
  · apply Spectrum.by_action
    intro x
    exact congrArg (fun L : Screen →ₗ[ℂ] Screen => high (L (splitAt x 0))) h
  · apply LinearMap.ext
    intro x
    exact congrArg (fun L : Screen →ₗ[ℂ] Screen => low (L (splitAt 0 x))) h

theorem board_commutes (A : RowMap) (D : Panel) (T : RowMap) :
    board D T ∈ endSpace (board 1 A) ↔ T ∈ endSpace A := by
  rw [end_iff,end_iff]
  constructor
  · intro h x
    exact congrArg low (h (splitAt 0 x))
  · intro h x
    apply equal_parts
    · rw [board_high,board_high,board_high,board_high,Matrix.one_mulVec,Matrix.one_mulVec]
    · exact h (low x)

end BHP3Rect.Full
