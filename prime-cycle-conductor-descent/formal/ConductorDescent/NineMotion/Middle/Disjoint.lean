module

public import ConductorDescent.NineMotion.Middle.ListCheck
import Mathlib.Data.Finset.Powerset

/-!
# Covering every possible second mask

The strictly ordered list already has the cardinality
of the appropriate family of five-element subsets.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

open Triples Finset

variable {i : ℕ} {T : Mask}

private theorem total (hi : i < 183) :
    ((univ \ seed i).powersetCard 5).card = length i := by
  rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,Pairs.size_seed hi,
    Pairs.count,length]
  split <;> decide +kernel

theorem sorted.cover (h : sorted i) (hi : i < 183) (ht : T.card = 5)
    (hd : Disjoint (seed i) T) : ∃ a < length i, pick i a = T := by
  let D := (univ \ seed i).powersetCard 5
  have mem (A : Mask) (hc : A.card = 5) (hg : Disjoint (seed i) A) : A ∈ D := by
    apply mem_powersetCard.mpr
    exact ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _,fun hy => disjoint_left.mp hg hy hx⟩,hc⟩
  have inj : Set.InjOn (pick i) ↑(range (length i)) := by
    intro x hx y hy he
    rw [mem_coe,mem_range] at hx hy
    have hh := congrArg Triples.index he
    rcases lt_trichotomy x y with hlt|heq|hgt
    · exact ((h.strict hlt hy).ne hh).elim
    · exact heq
    exact ((h.strict hgt hx).ne hh.symm).elim
  have hsub : (range (length i)).image (pick i) ⊆ D := by
    intro A hA
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    exact mem _ (h.size (mem_range.mp ha)) (apart _ _)
  have he : (range (length i)).image (pick i) = D := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn inj,card_range]
    exact (total hi).le
  obtain ⟨a,ha,hx⟩ := mem_image.mp (he.symm ▸ mem T ht hd :
    T ∈ (range (length i)).image (pick i))
  exact ⟨a,mem_range.mp ha,hx⟩

end ConductorDescent.NineMotion.Middle.Rows
