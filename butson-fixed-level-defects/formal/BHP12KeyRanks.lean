module

public import BHP12KeyRows
import Mathlib.LinearAlgebra.Span.Defs

public section

/- The change of variables on velocities is linear over the same field,
   including ℚ.  The power is ordinary and has order 25^r. -/
noncomputable section

namespace BHP12Maximum.KeyFirst
open Butson.SheetMeasure.Moments (tensor)
open Butson.LinearDephase (anchored)
open BHP3Rect.Numbered (rows)

variable {K : Type} [Field K] {r : ℕ}

private theorem read_rank (R S : Submodule K (Grid r K))
    (h : ∀ X, view X ∈ R ↔ X ∈ S) :
    Module.finrank K R = Module.finrank K S := by
  let e : S ≃ₗ[K] R :=
    { toFun := fun X => ⟨_, (h X.val).mpr X.property⟩
      invFun := fun X => ⟨view X.val, (h (view X.val)).mp (by
        rw [again]
        exact X.property)⟩
      left_inv := fun X => Subtype.ext (again X.val)
      right_inv := fun X => Subtype.ext (again X.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearEquiv.finrank_eq e).symm

variable {A : Board} {f : F → F → F}

theorem full_rank (h : Agrees A f) (σ : K →+* ℂ) (r : ℕ) :
    Module.finrank K (rows σ (tensor r A)) = fullRank σ f r := by
  have raw : rowSet σ f r = (rows σ (tower f r) : Set (Grid r K)) := rfl
  rw [fullRank, raw, Submodule.span_eq]
  exact read_rank (r := r) _ _ (row_iff h σ)

theorem first_rank (h : Agrees A f) (σ : K →+* ℂ) (r : ℕ) :
    Module.finrank K ↥(rows σ (tensor r A) ⊓ anchored K (zeroWord r)) =
      firstRank σ f r := by
  let S := rows σ (tower f r) ⊓ anchored K (zeroWord r)
  have raw : anchorSet σ f r = (S : Set (Grid r K)) := rfl
  rw [firstRank, raw, Submodule.span_eq]
  apply read_rank (r := r)
  intro X
  exact and_congr (row_iff h σ X) (first_iff X)

/-- Absolute difference of the full real and rational tensor defects per matrix entry. -/
def value (A : Board) (r : ℕ) : ℝ :=
  |(Module.finrank ℝ (rows Complex.ofRealHom (tensor r A)) : ℝ) -
    Module.finrank ℚ (rows (Rat.castHom ℂ) (tensor r A))| / ((25 : ℝ)^r)^2

theorem read (h : Agrees A f) : value A = fullGap f := by
  funext r
  rw [value, full_rank h Complex.ofRealHom r, full_rank h (Rat.castHom ℂ) r, fullGap]

end BHP12Maximum.KeyFirst
