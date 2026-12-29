module

public import Cyc22ZeroRepeatExpGrouping
public import Cyc22ZeroRepeatFixedImageSign
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

public section

noncomputable section

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Equiv Equiv.Perm
open scoped BigOperators

private noncomputable def injectiveChoices : Finset (Fin 5 → Fin 9) := by
  classical
  exact Finset.univ.filter Function.Injective

private def choiceImage (k : Fin 5 → Fin 9) : Finset (Fin 9) := Finset.univ.image k

/-- Actual images of the injective exponent choices; a finite set, so each
image contributes once independently of its many input permutations. -/
@[expose] def exponentImages : Finset (Finset (Fin 9)) :=
  (Finset.univ : Finset (Fin 9)).powersetCard 5

private theorem choiceImage_range (k : Fin 5 → Fin 9) :
    Set.range k = (choiceImage k : Set (Fin 9)) := by
  ext x
  simp [choiceImage, Set.mem_range]

theorem exponentImage_card (s : ↥exponentImages) : s.val.card = 5 :=
  (Finset.mem_powersetCard.mp s.property).2

private theorem choice_images_eq :
    injectiveChoices.image choiceImage = exponentImages := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
    have hi : Function.Injective k := (Finset.mem_filter.mp hk).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [choiceImage, Finset.card_image_of_injective _ hi]
    simp
  · intro hs
    let e := s.orderEmbOfFin (exponentImage_card ⟨s,hs⟩)
    refine Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.injective⟩,?_⟩
    apply Finset.coe_injective
    rw [← choiceImage_range]
    exact Finset.range_orderEmbOfFin s _

/-- The increasing listing, not a new assignment on the physical columns. -/
noncomputable def sortedImageEmbedding (s : ↥exponentImages) : Fin 5 ↪ Fin 9 :=
  (s.val.orderEmbOfFin (exponentImage_card s)).toEmbedding

theorem sortedImageEmbedding_eq (s : ↥exponentImages) (h : s.val.card = 5) :
    sortedImageEmbedding s = (s.val.orderEmbOfFin h).toEmbedding := by rfl

private theorem sortedImageEmbedding_range (s : ↥exponentImages) :
    Set.range (sortedImageEmbedding s : Fin 5 → Fin 9) = (s.val : Set (Fin 9)) :=
  Finset.range_orderEmbOfFin s.val (exponentImage_card s)

private noncomputable def imageFibre (s : Finset (Fin 9)) : Finset (Fin 5 → Fin 9) := by
  classical
  exact injectiveChoices.filter fun k => choiceImage k = s

private def imageFibreEquiv (s : ↥exponentImages) :
    ↥(imageFibre s.val) ≃ SameImage (sortedImageEmbedding s) where
  toFun k := by
    classical
    have hk := Finset.mem_filter.mp k.property
    have hi : Function.Injective k.val := (Finset.mem_filter.mp hk.1).2
    refine ⟨⟨k.val,hi⟩, ?_⟩
    change Set.range k.val = _
    rw [choiceImage_range, hk.2, sortedImageEmbedding_range]
  invFun k := by
    classical
    refine ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,k.val.injective⟩,?_⟩⟩
    ext x
    change x ∈ (choiceImage (k.val : Fin 5 → Fin 9) : Set (Fin 9)) ↔ x ∈ (s.val : Set (Fin 9))
    rw [← choiceImage_range, k.property, sortedImageEmbedding_range]
  left_inv k := Subtype.ext rfl
  right_inv k := Subtype.ext rfl

private theorem fixed_fibre_det {R : Type*} [CommRing R]
    (A : Matrix (Fin 5) (Fin 9) R) (B : Matrix (Fin 9) (Fin 5) R)
    (s : ↥exponentImages) :
    (∑ k ∈ imageFibre s.val, (A.submatrix id k).det * ∏ j, B (k j) j) =
      (A.submatrix id (sortedImageEmbedding s)).det *
        (B.submatrix (sortedImageEmbedding s) id).det := by
  classical
  let e := sortedImageEmbedding s
  let p := (sameImagePermEquiv e).trans (imageFibreEquiv s).symm
  let w : ↥(imageFibre s.val) → R := fun k =>
    (A.submatrix id k.val).det * ∏ j, B (k.val j) j
  have reads (σ : Equiv.Perm (Fin 5)) :
      (p σ).val = fun j => e (σ j) := by
    funext j
    exact sameImagePermEquiv_apply e σ j
  calc
    _ = ∑ k : ↥(imageFibre s.val), w k := by
      exact (Finset.sum_coe_sort (imageFibre s.val)
        (fun k => (A.submatrix id k).det * ∏ j, B (k j) j)).symm
    _ = ∑ σ : Equiv.Perm (Fin 5), w (p σ) := (p.sum_comp w).symm
    _ = ∑ σ : Equiv.Perm (Fin 5),
        (A.submatrix id (fun j => e (σ j))).det * ∏ j, B (e (σ j)) j := by
      apply Finset.sum_congr rfl
      intro σ _
      dsimp only [w]
      rw [reads]
    _ = _ := fixed_sorted_group A B e

/-- Exact whole sum reindexing for the 5×9 and 9×5 rectangles. Each summand
uses the same sorted listing for both minors, so no extra sign survives. -/
theorem rectangular_det_by_sorted_images {R : Type*} [CommRing R]
    (A : Matrix (Fin 5) (Fin 9) R) (B : Matrix (Fin 9) (Fin 5) R) :
    (A*B).det = ∑ s : ↥exponentImages,
      (A.submatrix id (sortedImageEmbedding s)).det *
        (B.submatrix (sortedImageEmbedding s) id).det := by
  classical
  let w : (Fin 5 → Fin 9) → R := fun k =>
    (A.submatrix id k).det * ∏ j, B (k j) j
  have maps (k : Fin 5 → Fin 9) (hk : k ∈ injectiveChoices) : choiceImage k ∈ exponentImages :=
    choice_images_eq ▸ Finset.mem_image_of_mem choiceImage hk
  calc
    _ = ∑ k ∈ injectiveChoices, w k := by
      rw [rectangular_det_expand]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ absent
      have noninj : ¬ Function.Injective k := fun h =>
        absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      unfold w
      rw [det_duplicate_choice A noninj, zero_mul]
    _ = ∑ s ∈ exponentImages, ∑ k ∈ imageFibre s, w k :=
      (Finset.sum_fiberwise_of_maps_to maps w).symm
    _ = ∑ s : ↥exponentImages, ∑ k ∈ imageFibre s.val, w k :=
      (Finset.sum_coe_sort _ _).symm
    _ = _ := Finset.sum_congr rfl fun s _ => fixed_fibre_det A B s

end RF.CyclicRootRoles.At22.ZeroRepeat

end

end
