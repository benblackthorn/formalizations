module

public import ConductorDescent.Applications.CoverOrbit

/-!
# A complementary set of unused differences

If the second mask has n sites with n greater than ten,
choose 24−n unused differences. Their difference support
against the five sites misses the whole original lower mask.
This changes the large lengths to short ones.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

/-- The possible physical lengths of a level with at most four pentagons. -/
@[expose]
def Length (n : ℕ) : Prop := 4 ≤ n ∧ n ≤ 20 ∧ (5 ∣ n ∨ 5 ∣ n + 1)

variable {S T : Finset (ZMod 29)}

theorem no_partner (hs : S.card = 5) (ht : Length T.card) : ¬Partner S T := by
  intro h
  have hh := h.size hs
  have hh' : Short T.card ∨ Short (24 - T.card) := by unfold Length at ht; unfold Short; omega
  rcases hh' with hl | hl
  · exact impossible hs hl hh (Or.inl h)
  obtain ⟨E, he, hc⟩ := exists_subset_card_eq (show 24 - T.card ≤ (differenceSet S T)ᶜ.card by
    rw [card_compl, ZMod.card]; omega)
  have hd : T ⊆ (differenceSet S E)ᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro hg
    obtain ⟨b, hb, a, ha, rfl⟩ := mem_differenceSet.mp hg
    exact mem_compl.mp (he hb) (mem_differenceSet.mpr ⟨_, hi, _, ha, sub_sub_cancel _ _⟩)
  have hm := card_le_card hd
  rw [card_compl, ZMod.card] at hm
  unfold Length at ht
  apply impossible hs (show Short E.card by rwa [hc]) (by omega)
  exact Or.inr ⟨T, hd, by omega, h⟩

end ConductorDescent.ThinProducts
