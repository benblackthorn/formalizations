module

public import ConductorDescent.Basic.LabelSets
public import ConductorDescent.SmallNorm.Labels

/-!
# Equal labels at four sites

If four sites carry three or more labels, deleting either
endpoint of a collision leaves an injection. This leaves at
most two ordered pairs of distinct sites with equal labels.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Finset

private theorem contacts_bound {L : Fin 4 → ℂ} (many : 3 ≤ (contacts L).card) :
    (univ.image L).card ≤ 2 := by
  by_contra! large
  have inj (a b : Fin 4) (ne : a ≠ b) (eq : L a = L b) : Set.InjOn L ↑(univ.erase a) := by
    have sub : univ.image L ⊆ (univ.erase a).image L := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      by_cases h : x = a
      · exact mem_image.mpr ⟨b, mem_erase.mpr ⟨ne.symm, mem_univ _⟩,
          eq.symm.trans (congrArg L h.symm)⟩
      exact mem_image_of_mem _ (mem_erase.mpr ⟨h, mem_univ _⟩)
    apply card_image_iff.mp
    have low := large.trans_le (card_le_card sub)
    refine le_antisymm card_image_le ?_
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact low
  obtain ⟨⟨a, b⟩, hit⟩ := card_pos.mp ((by decide : 0 < 3).trans_le many)
  obtain ⟨edge, eq⟩ := mem_filter.mp hit
  have diff : a ≠ b := (mem_offDiag.mp edge).2.2
  have sub : contacts L ⊆ {(a, b), (b, a)} := by
    rintro ⟨x, y⟩ h
    obtain ⟨e, hxy⟩ := mem_filter.mp h
    have ne : x ≠ y := (mem_offDiag.mp e).2.2
    have through (i : Fin 4) (hi : Set.InjOn L ↑(univ.erase i)) : x = i ∨ y = i := by
      by_contra! bad
      exact ne (hi (mem_erase.mpr ⟨bad.1, mem_univ _⟩) (mem_erase.mpr ⟨bad.2, mem_univ _⟩) hxy)
    have first := through a (inj a b diff eq)
    have second := through b (inj b a diff.symm eq.symm)
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    grind
  exact (by decide : ¬ 3 ≤ 2) (many.trans ((card_le_card sub).trans card_le_two))

theorem contacts_cover {L : Fin 4 → ℂ} (many : 3 ≤ (contacts L).card) :
    ∃ a, ∀ x, L x = L 0 ∨ L x = a := by
  let S := (univ.image L).erase (L 0)
  have few : S.card ≤ 1 := by
    unfold S
    rw [card_erase_of_mem (mem_image_of_mem L (mem_univ 0))]
    have := contacts_bound many
    omega
  by_cases h : S.Nonempty
  · obtain ⟨a, ha⟩ := h
    refine ⟨a, fun x => or_iff_not_imp_left.mpr fun ne => ?_⟩
    exact card_le_one.mp few _ (mem_erase.mpr ⟨ne, mem_image_of_mem L (mem_univ x)⟩) _ ha
  exact ⟨L 0, fun x => or_iff_not_imp_left.mpr fun ne =>
    (h ⟨_, mem_erase.mpr ⟨ne, mem_image_of_mem L (mem_univ x)⟩⟩).elim⟩

end ConductorDescent.SmallNorm.Time.Ten
