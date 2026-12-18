module

public import ConductorDescent.Applications.CoverTransform
import Mathlib.Tactic.Ring

/-!
# Obtaining the common triple

A table of these sizes supported on at most the sum of the
two lengths has more than twice as many entries as positions.
Normalize three upper sites at one such difference.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

variable {S T : Finset (ZMod 29)}

private theorem three (hs : S.card = 5) (ht : Short T.card)
    (hl : (differenceSet S T).card ≤ 5 + T.card) :
    ∃ d, 2 < (S.filter fun i => i - d ∈ T).card := by
  by_contra! hh
  have h (d : ZMod 29) : differenceCount S T d ≤ 2 := by rw [column_count]; exact hh d
  have he := sum_le_card_nsmul (differenceSet S T) (differenceCount S T) 2 (fun d _ => h d)
  rw [differenceCount_total (Subset.refl _), smul_eq_mul, hs] at he
  unfold Short at ht
  omega

theorem impossible (hs : S.card = 5) (ht : Short T.card)
    (hl : (differenceSet S T).card ≤ 5 + T.card) : ¬OptionAt S T := by
  obtain ⟨d, hd⟩ := three hs ht hl
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := two_lt_card.mp hd
  obtain ⟨a, b, z, ha, hz, he⟩ := normalize _ _ _ huv huw hvw
  have hc (i : ZMod 29) (hi : i ∈ ({u, v, w} : Finset (ZMod 29))) :
      i ∈ S ∧ i - d ∈ T := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact mem_filter.mp hu
    · exact mem_filter.mp hv
    exact mem_filter.mp hw
  intro h
  apply common hz ((card_transform ha b S).trans hs)
    (T := transform a (a * d + b) T) (by rw [card_transform ha]; exact ht)
    _ _ _ (h.reindex ha _ _)
  · rw [transform_table, card_transform ha, card_transform ha]
    exact hl
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (he hi)
    exact mem_image_of_mem _ (hc x hx).1
  intro i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (he hi)
  exact mem_image.mpr ⟨x - d, (hc x hx).2, by ring⟩

end ConductorDescent.ThinProducts
