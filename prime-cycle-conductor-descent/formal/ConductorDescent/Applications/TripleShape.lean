module

public import ConductorDescent.Applications.TripleReindex

/-!
# Reordering the three masks

The skew between any two parts determines the other two.
Rotate the parts until the first is smallest and record
the original middle part.
-/

public section

namespace ConductorDescent.Triples

/-- Every occupied digit occurs either four or zero times modulo five. -/
@[expose]
def Size (S : Part) : Prop := 0 < S.card ∧ (5 ∣ S.card ∨ 5 ∣ S.card + 1)

/-- Three nonempty parts meeting the row congruences. -/
structure Shape (M E F : Part) : Prop where
  cover : ∀ x, (x ∈ M ∧ x ∉ E ∧ x ∉ F) ∨
    (x ∉ M ∧ x ∈ E ∧ x ∉ F) ∨ (x ∉ M ∧ x ∉ E ∧ x ∈ F)
  middle : Size M
  plus : Size E
  minus : Size F

variable {M E F : Part}

theorem Shape.cycle (h : Shape M E F) : Shape E F M := by
  refine ⟨fun x => ?_, h.plus, h.minus, h.middle⟩
  rcases h.cover x with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · exact .inr (.inr ⟨hy, hz, hx⟩)
  · exact .inl ⟨hy, hz, hx⟩
  exact .inr (.inl ⟨hy, hz, hx⟩)

theorem Shape.rest (h : Shape M E F) : (M ∪ E)ᶜ = F := by
  ext x
  rw [Finset.mem_compl, Finset.mem_union]
  rcases h.cover x with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;> simp [*]

theorem Shape.away (h : Shape M E F) : Disjoint M E := by
  apply Finset.disjoint_left.mpr
  intro x hm he
  rcases h.cover x with hh | hh | hh
  · exact (hh.2.1 he).elim
  · exact (hh.1 hm).elim
  exact (hh.1 hm).elim

theorem Shape.total (h : Shape M E F) : M.card + E.card + F.card = 29 := by
  have hc := Finset.card_compl (M ∪ E)
  rw [h.rest, Finset.card_union_of_disjoint h.away, ZMod.card] at hc
  have hb := (M ∪ E).card_le_univ
  rw [Finset.card_union_of_disjoint h.away, ZMod.card] at hb
  omega

private theorem Shape.step (h : Shape M E F) (hb : Balanced E F) : Balanced M E := by
  intro t
  have hs (x) : ink M x = 1 - ink E x - ink F x := by
    rcases h.cover x with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;>
      simp [ink, hx, hy, hz]
  have he := Equiv.sum_comp (Equiv.addRight t) (ink E)
  simp only [Equiv.coe_addRight] at he
  have ho := hb t
  rw [edge, edge] at ho ⊢
  simp only [hs, sub_mul, one_mul, mul_sub, mul_one, Finset.sum_sub_distrib, he, ho]

theorem Shape.edges (h : Shape M E F) (hb : Balanced E F) : Balanced M E ∧ Balanced F M :=
  ⟨h.step hb, h.cycle.cycle.step (h.step hb)⟩

private theorem Shape.admits (h : Shape M E F) (hb : Balanced M E) (he : M.card ≤ E.card)
    (hf : M.card ≤ F.card) : Admits M E := by
  refine ⟨?_, h.away, hb⟩
  have ht := h.total
  obtain ⟨h₁, h₂⟩ := h.middle
  obtain ⟨h₃, h₄⟩ := h.plus
  obtain ⟨h₅, h₆⟩ := h.minus
  unfold Fits
  omega

theorem Shape.record (h : Shape M E F) (hb : Balanced E F) :
    ∃ X : Record, Admits X.1.1 X.1.2 ∧ X.2 < 3 ∧
      pick X 0 = M ∧ pick X 1 = E ∧ pick X 2 = F := by
  obtain ⟨hme, hfm⟩ := h.edges hb
  by_cases h₁ : M.card ≤ E.card ∧ M.card ≤ F.card
  · exact ⟨((M, E), 0), h.admits hme h₁.1 h₁.2, by simp, rfl, rfl, h.rest⟩
  by_cases h₂ : E.card ≤ F.card
  · exact ⟨((E, F), 2), h.cycle.admits hb h₂ (by omega), by simp, h.cycle.rest,
      by simp [pick, part], by simp [pick, part]⟩
  exact ⟨((F, M), 1), h.cycle.cycle.admits hfm (by omega) (by omega), by simp,
    rfl, h.cycle.cycle.rest, by simp [pick, part]⟩

end ConductorDescent.Triples
