module

public import BHP12TransposeRows

public section

noncomputable section
namespace BHP12Block
open BHP3Rect.Numbered (rows)
open Butson.LinearDephase (anchored)

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K]
variable {A B : Matrix I I ℂ} {t : ℂ}

/-- Restrict the reindexed transpose to a linear equivalence of the two solution spaces. -/
private def changeOfSlots (e f : Equiv.Perm I)
    (U V : Submodule K (Matrix I I K))
    (go : ∀ X ∈ U, turn e f X ∈ V)
    (rev : ∀ Y ∈ V, turn f.symm e.symm Y ∈ U) :
    ↥U ≃ₗ[K] ↥V where
  toFun X := ⟨turn e f X.val, go X.val X.property⟩
  invFun Y := ⟨turn f.symm e.symm Y.val, rev Y.val Y.property⟩
  left_inv X := Subtype.ext (turn_twice e f X.val)
  right_inv Y := Subtype.ext (turn_twice f.symm e.symm Y.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ranks (σ : K →+* ℂ) (ht : t ≠ 0)
    (hA : back t A * A = 1) (hB : back t B * B = 1)
    (e f : Equiv.Perm I) (eq : B = turn e f A)
    (o : I) (he : e o = o) (hf : f o = o) :
    Module.finrank K (rows σ B) = Module.finrank K (rows σ A) ∧
    Module.finrank K ↥(rows σ B ⊓ anchored K o) =
      Module.finrank K ↥(rows σ A ⊓ anchored K o) := by
  have rev : turn f.symm e.symm B = A := by rw [eq,turn_twice]
  have go (X : Matrix I I K) (hx : X ∈ rows σ A) : turn e f X ∈ rows σ B := by
    rw [eq]
    exact turned_rows σ A X ht hA e f hx
  have inv (Y : Matrix I I K) (hy : Y ∈ rows σ B) :
      turn f.symm e.symm Y ∈ rows σ A := by
    have a := turned_rows σ B Y ht hB f.symm e.symm hy
    rw [rev] at a
    exact a
  have he' : e.symm o = o := e.injective ((e.apply_symm_apply o).trans he.symm)
  have hf' : f.symm o = o := f.injective ((f.apply_symm_apply o).trans hf.symm)
  refine ⟨(changeOfSlots e f (rows σ A) (rows σ B) go inv).finrank_eq.symm, ?_⟩
  exact (changeOfSlots e f (rows σ A ⊓ anchored K o) (rows σ B ⊓ anchored K o)
    (fun X h => ⟨go X h.1, turned_mark X e f o he hf h.2⟩)
    (fun Y h => ⟨inv Y h.1, turned_mark Y f.symm e.symm o hf' he' h.2⟩)).finrank_eq.symm

end BHP12Block
