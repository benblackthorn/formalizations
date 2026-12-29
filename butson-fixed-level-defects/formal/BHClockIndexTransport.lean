module

public import BHP3OrderedDefects

public section

/- Change the index set, not the matrix, field or first-row/column
   constraint. The forward and inverse maps retain all ordered cells. -/
noncomputable section

namespace Butson.ClockPlacement
open BHP3Rect Butson.LinearDephase
open scoped ComplexConjugate

variable {I J : Type}

/-- Simultaneous reindexing of rows and columns as a linear equivalence. -/
@[expose] def pull (K : Type) [Field K] (e : I ≃ J) : Matrix J J K ≃ₗ[K] Matrix I I K where
  toFun X := Matrix.of fun i j => X (e i) (e j)
  invFun Y := Matrix.of fun i j => Y (e.symm i) (e.symm j)
  left_inv X := by
    apply Matrix.ext
    intro i j
    change X (e (e.symm i)) (e (e.symm j)) = X i j
    rw [e.apply_symm_apply, e.apply_symm_apply]
  right_inv Y := by
    apply Matrix.ext
    intro i j
    change Y (e.symm (e i)) (e.symm (e j)) = Y i j
    rw [e.symm_apply_apply, e.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {K : Type} [Field K]

/-- Restrict the pullback by a change of indices to the two corresponding subspaces. -/
private def restrict (e : I ≃ J) (A : Submodule K (Matrix I I K))
    (B : Submodule K (Matrix J J K)) (ok : ∀ X, pull K e X ∈ A ↔ X ∈ B) :
    B ≃ₗ[K] A where
  toFun X := ⟨pull K e X.val, (ok _).mpr X.property⟩
  invFun Y := ⟨(pull K e).symm Y.val, by
    apply (ok _).mp
    rw [(pull K e).apply_symm_apply]
    exact Y.property⟩
  left_inv X := Subtype.ext ((pull K e).symm_apply_apply X.val)
  right_inv Y := Subtype.ext ((pull K e).apply_symm_apply Y.val)
  map_add' X Y := Subtype.ext (map_add (pull K e) X.val Y.val)
  map_smul' c X := Subtype.ext (map_smul (pull K e) c X.val)

variable [Fintype I] [Fintype J]

theorem row_iff (e : I ≃ J) (σ : K →+* ℂ) (H : Matrix J J ℂ) (X : Matrix J J K) :
    pull K e X ∈ Numbered.rows σ (pull ℂ e H) ↔ X ∈ Numbered.rows σ H := by
  have edge (i k : I) :
      (∑ j : I, pull ℂ e H i j * conj (pull ℂ e H k j) *
        (σ (pull K e X i j) - σ (pull K e X k j))) =
      ∑ j : J, H (e i) j * conj (H (e k) j) * (σ (X (e i) j) - σ (X (e k) j)) :=
    Equiv.sum_comp e (fun j => H (e i) j * conj (H (e k) j) *
      (σ (X (e i) j) - σ (X (e k) j)))
  constructor
  · intro f i k hik
    have y := (edge (e.symm i) (e.symm k)).symm.trans
      (f (e.symm i) (e.symm k) (fun h => hik (e.symm.injective h)))
    simpa only [e.apply_symm_apply] using y
  · intro f i k hik
    exact (edge i k).trans (f (e i) (e k) (fun h => hik (e.injective h)))

theorem full_rank (e : I ≃ J) (σ : K →+* ℂ) (H : Matrix J J ℂ) :
    Module.finrank K (Numbered.rows σ (pull ℂ e H)) =
      Module.finrank K (Numbered.rows σ H) :=
  (restrict e (Numbered.rows σ (pull ℂ e H)) (Numbered.rows σ H)
    (row_iff e σ H)).finrank_eq.symm

end Butson.ClockPlacement
