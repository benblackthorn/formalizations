module

public import ConductorDescent.Applications.DifferenceSets
import Mathlib.Order.Interval.Finset.Nat

/-!
# The order of the lower sites

The two sites zero and one are already in the partial mask.
If k more sites remain after choosing its next largest new
site, that site has representative at least k+2.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

variable {S T : Finset (ZMod 29)} {z : ZMod 29} {k : ℕ}

theorem last_site (hs : {0, 1, z} ⊆ S) (hk : (T \ S).card = k + 1) :
    ∃ i ∈ T \ S, k + 2 ≤ i.val ∧
      (T \ insert i S).card = k ∧ ∀ j ∈ T \ insert i S, j.val < i.val := by
  obtain ⟨i, hi, hm⟩ := exists_max_image (T \ S) ZMod.val (card_pos.mp (by omega))
  have he : T \ insert i S = (T \ S).erase i := by
    ext
    simp only [mem_sdiff, mem_insert, mem_erase]
    tauto
  have hl (j) (hj : j ∈ T \ insert i S) : j.val < i.val := by
    rw [he, mem_erase] at hj
    exact lt_of_le_of_ne (hm j hj.2) ((ZMod.val_injective 29).ne hj.1)
  have hc : (T \ insert i S).card = k := by
    rw [he, card_erase_of_mem hi, hk, Nat.add_sub_cancel]
  have hb : (T \ S).image ZMod.val ⊆ Ico 2 (i.val + 1) := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    refine mem_Ico.mpr ⟨?_, Nat.lt_succ_of_le (hm j hj)⟩
    by_contra! hn
    have he : j = 0 ∨ j = 1 := by
      rcases (show j.val = 0 ∨ j.val = 1 by omega) with he | he
      · exact Or.inl (ZMod.val_injective 29 he)
      exact Or.inr (ZMod.val_injective 29 he)
    exact (mem_sdiff.mp hj).2 (hs (by rcases he with rfl | rfl <;> simp))
  have hh := card_le_card hb
  rw [card_image_of_injective _ (ZMod.val_injective _), hk, Nat.card_Ico] at hh
  exact ⟨i, hi, by omega, hc, hl⟩

end ConductorDescent.ThinProducts
