module

public import BHMinimalityStatement
public import BHMainTangentCore
import BHMainExceptionalSpaces

public section

noncomputable section

namespace BHMinimality

open BHT11Amplify (full rational hadamard gap)
open BHMain.Exceptional
open BHT11Prime.MarkCut (Ordered)
open scoped ComplexConjugate

variable {I J K : Type} [Fintype I] [Fintype J] [Field K]

theorem cut_rank {H : Matrix I I ℂ} (σ : K →+* ℂ) (a b : I) :
    BHMainRelative.cut σ H a b = held σ H a b := by
  change Module.finrank K ↥(Submodule.span K
    (↑(BHT11Prime.MarkCut.marked (space σ H) a b) : Set (Matrix I I K))) = _
  rw [Submodule.span_eq]; rfl

theorem of_full {H : Matrix I I ℂ} (hh : hadamard H)
    (e : full Complex.ofRealHom H = rational H) : EqualRanks H := by
  refine ⟨e, ?_⟩
  intro a b
  unfold rational at e
  rw [cut_full Complex.ofRealHom H hh a b, cut_full (Rat.castHom ℂ) H hh a b] at e
  rw [cut_rank, cut_rank]
  exact Nat.add_left_cancel e

theorem no_gap {H : Matrix I I ℂ} (h : EqualRanks H) : gap H = 0 := by
  rw [gap, h.1, Nat.sub_self]

private theorem pull (σ : K →+* ℂ) (e f : I ≃ J) (A : Matrix J J ℂ) (X : Matrix J J K)
    (hx : X ∈ space σ A) : X.submatrix e f ∈ space σ (A.submatrix e f) := by
  change Ordered σ A X at hx
  intro i t ne
  exact (Equiv.sum_comp f (fun j => A (e i) j * conj (A (e t) j) *
    (σ (X (e i) j) - σ (X (e t) j)))).trans (hx _ _ (e.injective.ne ne))

omit [Fintype I] [Fintype J] in
private theorem undo {α : Type} (e f : I ≃ J) (X : Matrix J J α) :
    (X.submatrix e f).submatrix e.symm f.symm = X := by
  ext i j
  simp

/-- Reindex the phase equations and their unknowns together. -/
private def reindex (σ : K →+* ℂ) (e f : I ≃ J) (A : Matrix J J ℂ) :
    ↥(space σ A) ≃ₗ[K] ↥(space σ (A.submatrix e f)) where
  toFun X := ⟨X.val.submatrix e f, pull σ e f A X.val X.property⟩
  invFun Y := ⟨Y.val.submatrix e.symm f.symm, by
    have h := pull σ e.symm f.symm _ Y.val Y.property
    rw [undo] at h
    exact h⟩
  left_inv X := Subtype.ext (undo e f X.val)
  right_inv Y := Subtype.ext (undo e.symm f.symm Y.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem monomial_full (σ : K →+* ℂ) {H : Matrix I I ℂ} {A : Matrix J J ℂ}
    (h : Monomial H A) : full σ H = full σ A := by
  obtain ⟨e, f, r, c, hr, hc, eq⟩ := h
  have he : H = gauge (A.submatrix e f) r c := Matrix.ext eq
  rw [he, full_space, full_space, gauge_space σ _ hr hc]
  exact (reindex σ e f A).finrank_eq.symm

theorem transfer {H : Matrix I I ℂ} {A : Matrix J J ℂ}
    (hh : hadamard H) (h : Monomial H A) (eq : EqualRanks A) : EqualRanks H := by
  apply of_full hh
  rw [monomial_full _ h, eq.1, rational, rational, monomial_full _ h]

end BHMinimality
end
