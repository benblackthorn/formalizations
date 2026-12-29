module

public import Cyc22PlaneProgression

/-! Cover all 165 unordered short-band triples by the two disjoint families. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem cycle_view {Y : Keys} (h : Y ∈ cyclic) :
    ∃ a b c : F, CycleView a b c ∧ a + c = 2 * b ∧ Y = {a, b, c} := by
  obtain ⟨⟨b, d⟩, p, rfl⟩ := Finset.mem_image.mp h
  exact ⟨b + d, b, b - d, progress_cycle p, by ring, rfl⟩

theorem apart : Disjoint cyclic transitive := by
  apply Finset.disjoint_left.mpr
  intro Y h k
  obtain ⟨a, b, c, r, _, e⟩ := cycle_view h
  rw [e] at k
  exact cycle_outside r k

theorem triple_cover :
    cyclic ∪ transitive = (Finset.univ : Keys).powersetCard 3 := by
  apply Finset.eq_of_subset_of_card_le
  · intro Y h
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rcases Finset.mem_union.mp h with p | p
    · obtain ⟨a, b, c, r, _, e⟩ := cycle_view p
      rw [e, size_triple (cycle_sep r)]
    · obtain ⟨a, b, c, r, e⟩ := transitive_view p
      rw [e, size_triple (source_sep r)]
  · rw [Finset.card_union_of_disjoint apart, cyclic_card, transitive_card,
      Finset.card_powersetCard, Finset.card_univ, ZMod.card]; decide

private theorem fibre_card (A : Finset Keys) (B : Keys → Finset Keys)
    (S : Finset (Keys × Keys)) (mem : ∀ Y T, (Y,T) ∈ S ↔ Y ∈ A ∧ T ∈ B Y) :
    S.card = ∑ Y ∈ A, (B Y).card := by
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun p _ => (Sigma.mk p.1 p.2 : Σ _ : Keys, Keys))
  · rintro ⟨Y, T⟩ p
    exact Finset.mem_sigma.mpr ((mem Y T).mp p)
  · rintro ⟨Y, T⟩ _ ⟨J, R⟩ _ e
    exact congrArg (fun q : Σ _ : Keys, Keys => (q.1, q.2)) e
  · rintro ⟨Y, T⟩ p
    exact ⟨(Y,T),(mem Y T).mpr (Finset.mem_sigma.mp p),rfl⟩

theorem pairs_tally :
    pairs.card = ∑ Y ∈ (Finset.univ : Keys).powersetCard 3, (incidences Y).card := by
  apply fibre_card
  intro Y T
  rw [mem_pairs, Finset.mem_powersetCard, mem_incidences,
    and_iff_right (Finset.subset_univ _)]

theorem weighted_fibres (i j : ℕ)
    (cyc : ∀ a b c : F, CycleView a b c → a + c = 2 * b → (incidences {a, b, c}).card = i)
    (src : ∀ a b c : F, SourceView a b c → (incidences {a, b, c}).card = j) :
    pairs.card = 55 * i + 110 * j := by
  have e₁ : (∑ Y ∈ cyclic, (incidences Y).card) = ∑ _ ∈ cyclic, i := by
    apply Finset.sum_congr rfl
    intro Y p
    obtain ⟨a, b, c, h, m, e⟩ := cycle_view p
    rw [e, cyc a b c h m]
  have e₂ : (∑ Y ∈ transitive, (incidences Y).card) = ∑ _ ∈ transitive, j := by
    apply Finset.sum_congr rfl
    intro Y p
    obtain ⟨a, b, c, h, e⟩ := transitive_view p
    rw [e, src a b c h]
  rw [pairs_tally, ← triple_cover, Finset.sum_union apart, e₁, e₂]
  simp only [Finset.sum_const, cyclic_card, transitive_card, smul_eq_mul]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
