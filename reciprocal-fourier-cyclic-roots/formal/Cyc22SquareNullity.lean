module

public import Cyc22SquareBlocks
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Finset.SDiff

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Set of time and frequency labels of the order-22 arrangement. -/
abbrev Labels := Finset FourierTag22

/-- The actual selected tags, with residual V complemented. -/
@[expose] def sites (p : Masks) : Labels := c22LabelResidualMaskEquiv.symm p

theorem sites_apply (p : Masks) :
    sites p = c22SelectedTaggedLabels p.2ᶜ p.1 :=
  c22LabelResidualMaskEquiv_symm_apply p.1 p.2

theorem sites_mask (E : Labels) : sites (c22LabelResidualMaskEquiv E) = E :=
  c22LabelResidualMaskEquiv.symm_apply_apply E

theorem sites_injective : Function.Injective sites :=
  c22LabelResidualMaskEquiv.symm.injective

theorem sites_subset {p T : Masks} :
    sites p ⊆ sites T ↔ Below p T := by
  rw [sites_apply, sites_apply]
  constructor
  · intro h
    constructor
    · intro x hx
      exact (c22Inr_mem_selectedTaggedLabels _ _ _).mp
        (h ((c22Inr_mem_selectedTaggedLabels _ _ _).mpr hx))
    · apply Finset.compl_subset_compl.mp
      intro x hx
      exact (c22Inl_mem_selectedTaggedLabels _ _ _).mp
        (h ((c22Inl_mem_selectedTaggedLabels _ _ _).mpr hx))
  · intro h i hi
    cases i with
    | inl i =>
        exact (c22Inl_mem_selectedTaggedLabels _ _ _).mpr
          (Finset.compl_subset_compl.mpr h.2
            ((c22Inl_mem_selectedTaggedLabels _ _ _).mp hi))
    | inr i =>
        exact (c22Inr_mem_selectedTaggedLabels _ _ _).mpr
          (h.1 ((c22Inr_mem_selectedTaggedLabels _ _ _).mp hi))

/-- Signed integer subtraction avoids all truncation conventions. -/
@[expose] def loss (q : C22ProjectiveRoot) (E : Labels) : ℤ :=
  (E.card : ℤ) - ((c22PhysicalProjectiveDecone q).centralRank E : ℤ)

theorem loss_sites (q : C22ProjectiveRoot) (p : Masks) :
    loss q (sites p) = (p.1.card : ℤ) -
      ((c22OrderedFourierMinor q p.1 p.2).rank : ℤ) := by
  have h : Finset.univ \ p.2ᶜ = p.2 := by
    rw [← Finset.compl_eq_univ_sdiff, compl_compl]
  rw [loss, sites_apply, c22SelectedTaggedLabels_card,
    c22CentralRank_selectedTaggedLabels, h]
  omega

theorem deficit_sites (q : C22ProjectiveRoot) {p : Masks}
    (h : p.1.card ≤ p.2.card) :
    c22LiteralResidualSignedDeficit q p =
      (-1 : ℤ)^(p.1.card+p.2.card) * loss q (sites p) := by
  rw [c22LiteralResidualSignedDeficit, min_eq_left h, loss_sites]

private theorem rank_cap (q : C22ProjectiveRoot) (E : Labels) :
    (c22PhysicalProjectiveDecone q).centralRank E ≤ E.card := by
  have h := finrank_range_le_card (R := ℂ)
    (fun i : ↥E => (c22PhysicalProjectiveDecone q).form i.val)
  rw [Fintype.card_coe] at h
  exact h

theorem loss_nonneg (q : C22ProjectiveRoot) (E : Labels) : 0 ≤ loss q E := by
  have h := rank_cap q E
  unfold loss
  omega

private def plane (q : C22ProjectiveRoot) (E : Labels) : Submodule ℂ C22ProjectiveForm :=
  labelledSpan ℂ (c22PhysicalProjectiveDecone q).form E

private theorem plane_image (q : C22ProjectiveRoot) (E : Labels) :
    plane q E = Submodule.span ℂ ((c22PhysicalProjectiveDecone q).form '' (E : Set FourierTag22)) :=
  congrArg (Submodule.span ℂ)
    (Set.image_eq_range (c22PhysicalProjectiveDecone q).form (E : Set FourierTag22)).symm

private theorem plane_le (q : C22ProjectiveRoot) {A B : Labels} (h : A ⊆ B) :
    plane q A ≤ plane q B := by
  rw [plane_image, plane_image]
  exact Submodule.span_mono (Set.image_mono (show (A : Set FourierTag22) ⊆ B from h))

private theorem plane_union (q : C22ProjectiveRoot) (A B : Labels) :
    plane q (A ∪ B) = plane q A ⊔ plane q B := by
  rw [plane_image, plane_image, plane_image, Finset.coe_union, Set.image_union,
    Submodule.span_union]

private theorem rank_submodular (q : C22ProjectiveRoot) (A B : Labels) :
    (c22PhysicalProjectiveDecone q).centralRank (A ∪ B) +
      (c22PhysicalProjectiveDecone q).centralRank (A ∩ B) ≤
      (c22PhysicalProjectiveDecone q).centralRank A +
      (c22PhysicalProjectiveDecone q).centralRank B := by
  let : FiniteDimensional ℂ C22ProjectiveForm := by
    change FiniteDimensional ℂ (Module.Dual ℂ C22ProjectivePoint)
    infer_instance
  have h : plane q (A ∩ B) ≤ plane q A ⊓ plane q B :=
    le_inf (plane_le q Finset.inter_subset_left) (plane_le q Finset.inter_subset_right)
  change Module.finrank ℂ (plane q (A ∪ B)) + Module.finrank ℂ (plane q (A ∩ B)) ≤
    Module.finrank ℂ (plane q A) + Module.finrank ℂ (plane q B)
  rw [plane_union, ← Submodule.finrank_sup_add_finrank_inf_eq (plane q A) (plane q B)]
  exact Nat.add_le_add le_rfl (Submodule.finrank_mono h)

theorem loss_supermodular (q : C22ProjectiveRoot) (A B : Labels) :
    loss q A + loss q B ≤ loss q (A ∪ B) + loss q (A ∩ B) := by
  have h := rank_submodular q A B
  have k := Finset.card_union_add_card_inter A B
  unfold loss
  omega

theorem loss_mono (q : C22ProjectiveRoot) {A B : Labels} (h : A ⊆ B) :
    loss q A ≤ loss q B := by
  have h₁ := loss_supermodular q A (B \ A)
  rw [Finset.union_sdiff_of_subset h, Finset.inter_sdiff_self] at h₁
  have h₂ := loss_nonneg q (B \ A)
  have h₃ : loss q ∅ ≤ 0 := by
    rw [loss, Finset.card_empty]
    omega
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
