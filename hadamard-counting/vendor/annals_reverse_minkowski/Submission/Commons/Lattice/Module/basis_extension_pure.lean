/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

open Module Submodule
open scoped BigOperators

noncomputable section

namespace Commons.Lattice.Module


namespace BasisExtensionPure

/-! Finite index-block operations and basis extension over the integers for an
injective linear map whose range is the span of an initial basis block. -/

/-- The index shift `Fin (o - n0) → Fin o` given by adding `n0`. -/
def shiftFin {n0 o : ℕ} (hno : n0 ≤ o) : Fin (o - n0) → Fin o :=
  fun k => ⟨n0 + k.val, by omega⟩

lemma shiftFin_injective {n0 o : ℕ} (hno : n0 ≤ o) : Function.Injective (shiftFin hno) := by
  intro a b h
  apply Fin.ext
  have hv : (n0 + a.val) = n0 + b.val := congrArg Fin.val h
  omega

def blockEquivFun {n0 o : ℕ} (hno : n0 ≤ o) : (Fin n0 ⊕ Fin (o - n0)) → Fin o :=
  Sum.elim (Fin.castLE hno) (shiftFin hno)

def blockEquivInv {n0 o : ℕ} (hno : n0 ≤ o) : Fin o → (Fin n0 ⊕ Fin (o - n0)) :=
  fun j => if hj : j.val < n0 then Sum.inl ⟨j.val, hj⟩ else Sum.inr ⟨j.val - n0, by omega⟩

lemma blockEquiv_left {n0 o : ℕ} (hno : n0 ≤ o) (t : Fin n0 ⊕ Fin (o - n0)) :
    blockEquivInv hno (blockEquivFun hno t) = t := by
  cases t with
  | inl i =>
    dsimp [blockEquivFun, blockEquivInv]
    simp
  | inr k =>
    dsimp [blockEquivFun, blockEquivInv, shiftFin]
    have hk : ¬ (n0 + k.val < n0) := by omega
    simp [hk]

lemma blockEquiv_right {n0 o : ℕ} (hno : n0 ≤ o) (j : Fin o) :
    blockEquivFun hno (blockEquivInv hno j) = j := by
  dsimp [blockEquivFun, blockEquivInv]
  by_cases hj : j.val < n0
  · simp [hj]
  · have hcast : (shiftFin hno ⟨j.val - n0, by omega⟩ : Fin o) = j := by
      apply Fin.ext
      simp [shiftFin]
      omega
    simp [hj, hcast]

def blockEquiv {n0 o : ℕ} (hno : n0 ≤ o) : (Fin n0 ⊕ Fin (o - n0)) ≃ Fin o where
  toFun := blockEquivFun hno
  invFun := blockEquivInv hno
  left_inv := blockEquiv_left hno
  right_inv := blockEquiv_right hno

lemma isCompl_range_castLE_range_shiftFin {o n0 : ℕ} (hno : n0 ≤ o) :
    IsCompl (Set.range (fun i : Fin n0 => Fin.castLE hno i)) (Set.range (shiftFin hno)) := by
  constructor
  · rw [Set.disjoint_left]
    intro j hjs hjt
    rcases hjs with ⟨i, hi⟩
    rcases hjt with ⟨k, hk⟩
    have hv1 : i.val = j.val := congrArg Fin.val hi
    have hv2 : n0 + k.val = j.val := congrArg Fin.val hk
    omega
  · rw [codisjoint_iff]
    ext j
    constructor
    · intro h; trivial
    · intro h
      by_cases hlt : j.val < n0
      · left
        refine ⟨⟨j.val, hlt⟩, ?_⟩
        apply Fin.ext
        rfl
      · right
        refine ⟨⟨j.val - n0, by omega⟩, ?_⟩
        apply Fin.ext
        simp [shiftFin]
        omega

/-- Master lemma: given an injective linear map `i : N →ₗ M` whose range is the span of an initial
block of the basis `bM` of `M`, and any basis `bN0` of `N`, extend `i ∘ bN0` to a basis of `M`. -/
lemma exists_basis_extend_of_range_block {M N : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N]
    {o n0 : ℕ} (hno : n0 ≤ o)
    (i : N →ₗ[ℤ] M) (hi : i.ker = ⊥) (bM : Basis (Fin o) ℤ M) (bN0 : Basis (Fin n0) ℤ N)
    (hN : LinearMap.range i = span ℤ (Set.range fun j : Fin n0 => bM (Fin.castLE hno j))) :
    ∃ e : Basis (Fin o) ℤ M, ∀ j : Fin n0, (e (Fin.castLE hno j) : M) = i (bN0 j) := by
  classical
  let g₁ : Fin n0 → M := fun j => i (bN0 j)
  let g₂ : Fin (o - n0) → M := fun k => bM (shiftFin hno k)
  let fam : Fin n0 ⊕ Fin (o - n0) → M := Sum.elim g₁ g₂
  have hli₁ : LinearIndependent ℤ g₁ := by
    dsimp [g₁]
    change LinearIndependent ℤ (i ∘ bN0)
    exact (bN0.linearIndependent).map' i hi
  have hli₂ : LinearIndependent ℤ g₂ := by
    dsimp [g₂]
    exact bM.linearIndependent.comp (shiftFin hno) (shiftFin_injective hno)
  have hspan₁ : span ℤ (Set.range g₁) = LinearMap.range i := by
    calc
      span ℤ (Set.range g₁) = span ℤ (i '' Set.range bN0) := by
        congr 1
        change Set.range (i ∘ bN0) = i '' Set.range bN0
        rw [Set.range_comp]
      _ = Submodule.map i (span ℤ (Set.range bN0)) := (Submodule.map_span i (Set.range bN0)).symm
      _ = Submodule.map i ⊤ := by rw [bN0.span_eq]
      _ = LinearMap.range i := Submodule.map_top i
  have hspan₂ : span ℤ (Set.range g₂) = span ℤ (bM '' Set.range (shiftFin hno)) := by
    congr 1
    change Set.range (bM ∘ shiftFin hno) = bM '' Set.range (shiftFin hno)
    rw [Set.range_comp]
  have hNimg : LinearMap.range i = span ℤ (bM '' Set.range (fun j : Fin n0 => Fin.castLE hno j)) := by
    rw [hN]
    congr 1
    change Set.range (bM ∘ (fun j : Fin n0 => Fin.castLE hno j)) = bM '' Set.range (fun j : Fin n0 => Fin.castLE hno j)
    rw [Set.range_comp]
  have hst : IsCompl (Set.range (fun j : Fin n0 => Fin.castLE hno j)) (Set.range (shiftFin hno)) :=
    isCompl_range_castLE_range_shiftFin hno
  have hdisj : Disjoint (span ℤ (Set.range g₁)) (span ℤ (Set.range g₂)) := by
    rw [hspan₁, hNimg, hspan₂]
    exact (bM.linearIndependent.isCompl_span_image (h₂ := bM.span_eq) hst).disjoint
  have hspanfam : span ℤ (Set.range fam) = ⊤ := by
    calc
      span ℤ (Set.range fam) = span ℤ (Set.range g₁ ∪ Set.range g₂) := by
        congr 1
        ext x
        constructor
        · rintro ⟨t, rfl⟩
          cases t with
          | inl j => exact Or.inl ⟨j, rfl⟩
          | inr k => exact Or.inr ⟨k, rfl⟩
        · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
          · exact ⟨Sum.inl j, rfl⟩
          · exact ⟨Sum.inr k, rfl⟩
      _ = span ℤ (Set.range g₁) ⊔ span ℤ (Set.range g₂) := Submodule.span_union (Set.range g₁) (Set.range g₂)
      _ = LinearMap.range i ⊔ span ℤ (Set.range g₂) := by rw [hspan₁]
      _ = ⊤ := by
        rw [hNimg, hspan₂]
        exact codisjoint_iff.mp (bM.linearIndependent.isCompl_span_image (h₂ := bM.span_eq) hst).codisjoint
  have hsp : ⊤ ≤ span ℤ (Set.range fam) := le_of_eq hspanfam.symm
  let bT : Basis (Fin n0 ⊕ Fin (o - n0)) ℤ M :=
    Basis.mk (LinearIndependent.sum_type hli₁ hli₂ hdisj) hsp
  let e : Basis (Fin o) ℤ M := bT.reindex (blockEquiv hno)
  refine ⟨e, ?_⟩
  intro j
  have hsym : (blockEquiv hno).symm (Fin.castLE hno j) = Sum.inl j :=
    (blockEquiv hno).left_inv (Sum.inl j)
  have hmain : (e (Fin.castLE hno j) : M) = (bT (Sum.inl j) : M) := by
    dsimp [e]
    rw [Basis.reindex_apply]
    rw [hsym]
  rw [hmain]
  have hbt : (bT (Sum.inl j) : M) = i (bN0 j) := by
    dsimp [bT]
    simp [fam, g₁]
  exact hbt






end BasisExtensionPure


open BasisExtensionPure



end Commons.Lattice.Module

end
