module

public import Cyc22SquareKeys
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

theorem majority_doubles (U : Shore) : majority U + doubles U ≤ U.card := by
  have h₀ := Finset.card_le_card
    (show keys U 0 ∩ keys U 1 ⊆ keys U 0 from Finset.inter_subset_left)
  have h₁ := Finset.card_le_card
    (show keys U 0 ∩ keys U 1 ⊆ keys U 1 from Finset.inter_subset_right)
  rw [key_inter] at h₀ h₁
  rw [← key_majority,← key_total]
  omega

/-- Retain specified subsets of the two original key sets.
No independent choice of signs after the restriction is permitted. -/
theorem restrict_keys {U : Shore} {X Y : Keys}
    (hx : X ⊆ keys U 0) (hy : Y ⊆ keys U 1) :
    ∃ W ⊆ U, keys W 0 = X ∧ keys W 1 = Y := by
  classical
  let P (i : Fin 22) :=
    if c22ActualSiteParity i = 0 then c22ActualSiteResidue i ∈ X
    else c22ActualSiteResidue i ∈ Y
  let W := U.filter P
  refine ⟨W,Finset.filter_subset _ _,?_,?_⟩
  · apply Finset.ext
    intro r
    rw [mem_keys]
    change c22ActualSiteAtCRT 0 r ∈ U.filter P ↔ _
    rw [Finset.mem_filter]
    simp only [P,c22ActualSiteAtCRT_parity,c22ActualSiteAtCRT_residue,ite_true]
    exact ⟨fun h => h.2, fun h => ⟨mem_keys.mp (hx h),h⟩⟩
  · apply Finset.ext
    intro r
    rw [mem_keys]
    change c22ActualSiteAtCRT 1 r ∈ U.filter P ↔ _
    rw [Finset.mem_filter]
    simp only [P,c22ActualSiteAtCRT_parity,c22ActualSiteAtCRT_residue,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact ⟨fun h => h.2, fun h => ⟨mem_keys.mp (hy h),h⟩⟩

private theorem trim_sizes {x y k : ℕ} (h : k < max x y) (hl : min x y ≤ k) :
    max (min x k) (min y k) = k ∧
      min x k + min y k + max x y = x+y+k := by
  omega

/-- Remove the excess from the larger parity. -/
theorem trim_majority {U : Shore} {k : ℕ}
    (hu : k < majority U) (hk : U.card ≤ k + majority U) :
    ∃ W ⊆ U, majority W = k ∧ W.card + majority U = U.card + k := by
  have ht := key_total U
  rw [← key_majority] at hu hk
  obtain ⟨X,hx,hX⟩ := Finset.exists_subset_card_eq (min_le_left (keys U 0).card k)
  obtain ⟨Y,hy,hY⟩ := Finset.exists_subset_card_eq (min_le_left (keys U 1).card k)
  obtain ⟨W,hw,hw₀,hw₁⟩ := restrict_keys hx hy
  refine ⟨W,hw,?_⟩
  rw [← key_majority W,← key_total W,← key_majority U,← key_total U,hw₀,hw₁,hX,hY]
  exact trim_sizes hu (by omega)

private theorem reduce_overlap {X Y : Keys} {k : ℕ} (h : k ≤ (X ∩ Y).card) :
    ∃ S ⊆ X, S ∪ Y = X ∪ Y ∧ (S ∩ Y).card = k := by
  have hc := Finset.card_sdiff_add_card_inter X Y
  obtain ⟨S,h₁,h₂,hs⟩ := Finset.exists_subsuperset_card_eq
    (show X \ Y ⊆ X from Finset.sdiff_subset)
    (show (X \ Y).card ≤ (X \ Y).card + k by omega) (by omega)
  have he : S ∪ Y = X ∪ Y := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset_union h₂ (Finset.Subset.refl _)
    · have hle := Finset.union_subset_union h₁ (Finset.Subset.refl Y)
      rw [Finset.sdiff_union_self_eq_union] at hle
      exact hle
  refine ⟨S,h₂,he,?_⟩
  have hA := Finset.card_union_add_card_inter X Y
  have hB := Finset.card_union_add_card_inter S Y
  rw [he] at hB
  omega

/-- Remove one row from each of the unwanted doubles, preserving
all occupied keys and hence the exact number of remaining rows. -/
theorem trim_doubles {U : Shore} {k : ℕ} (hk : k ≤ doubles U) :
    ∃ W ⊆ U, doubles W = k ∧ W.card + doubles U = U.card + k := by
  rw [← key_inter] at hk
  obtain ⟨S,hs,hu,hi⟩ := reduce_overlap hk
  obtain ⟨W,hw,hw₀,hw₁⟩ := restrict_keys hs (Finset.Subset.refl _)
  have he : doubles W = k := by rw [← key_inter,hw₀,hw₁,hi]
  refine ⟨W,hw,he,?_⟩
  have h₁ := key_sizes U
  have h₂ := key_sizes W
  rw [hw₀,hw₁,hu,he] at h₂
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
