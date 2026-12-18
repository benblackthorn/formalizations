module

public import ConductorDescent.Applications.SlotWeights
import ConductorDescent.Applications.ThreeIncidences

/-!
# A relation not using the marked slots

With the maximal number of classes, only the two marked slots have
identity label. For a nonidentity label of odd order, an incidence with
a marked slot is determined by the other slot. Only two such incidences
are available. The third incidence therefore avoids both marks.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ}
  {s : CycleSlots (completedRow A) 5 6} {r : CycleSlots (completedRow B) 5 6}

private theorem mark_hit (s : CycleSlots (completedRow A) 5 6) :
    s.slot none ∈ Finset.univ.filter fun i =>
      (orientedLabel ∘ s.label) i = orientedLabel 1 :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg orientedLabel s.marked⟩

private theorem only_marks
    (hm : occurrences (orientedLabel ∘ s.label) (orientedLabel 1) +
      occurrences (orientedLabel ∘ r.label) (orientedLabel 1) = 2) :
    (∀ i, s.label i = 1 → i = s.slot none) ∧
      (∀ i, r.label i = 1 → i = r.slot none) := by
  have hs := Finset.card_pos.mpr ⟨_, mark_hit s⟩
  have hr := Finset.card_pos.mpr ⟨_, mark_hit r⟩
  unfold occurrences at hm
  constructor
  · intro i hi
    exact Finset.card_le_one.mp (by omega) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg orientedLabel hi⟩) _ (mark_hit s)
  intro i hi
  exact Finset.card_le_one.mp (by omega) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg orientedLabel hi⟩) _ (mark_hit r)

private theorem marked_count (s : CycleSlots (completedRow A) 5 6)
    (hm : ∀ i, s.label i = 1 → i = s.slot none) {z : ℂ} (hz : z ≠ z⁻¹)
    (hc : ∀ e ∈ incidences s.label z, s.label e.1 = 1 ∨ s.label e.2 = 1) :
    (incidences s.label z).card ≤ occurrences (orientedLabel ∘ s.label) (orientedLabel z) := by
  let f (e : Fin 6 × Fin 6) := if e.1 = s.slot none then e.2 else e.1
  have hf (e : Fin 6 × Fin 6) (he : e ∈ incidences s.label z) :
      (e = (s.slot none, f e) ∧ s.label (f e) = z⁻¹) ∨
        (e = (f e, s.slot none) ∧ s.label (f e) = z) := by
    have h := (Finset.mem_filter.mp he).2
    by_cases h₁ : e.1 = s.slot none
    · left
      rw [h₁, s.marked, one_mul, Complex.star_def, ← Complex.inv_eq_conj (s.unit _)] at h
      simp only [f, ite_eq_left h₁, ← h, inv_inv, and_true]
      exact Prod.ext h₁ rfl
    right
    have h₂ := hm _ ((hc e he).resolve_left (mt (hm _) h₁))
    rw [h₂, s.marked, star_one, mul_one] at h
    simp only [f, ite_eq_right h₁, h, and_true]
    exact Prod.ext rfl h₂
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hf e he with h | h
    · rw [Function.comp_apply, h.2, oriented_inv]
    rw [Function.comp_apply, h.2]
  intro a ha b hb hab
  rcases hf a ha with h | h <;> rcases hf b hb with g | g
  · exact h.1.trans (by rw [hab]; exact g.1.symm)
  · exact (hz (g.2.symm.trans (hab ▸ h.2))).elim
  · exact (hz (h.2.symm.trans (by rw [hab]; exact g.2))).elim
  exact h.1.trans (by rw [hab]; exact g.1.symm)

private theorem marked_positive (s : CycleSlots (completedRow A) 5 6)
    {z : ℂ} (hz : z ∈ labels A) : 0 < (incidences s.label z).card := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  apply Finset.card_pos.mpr
  refine ⟨(s.slot i, s.slot none), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp only [s.marked, star_one, mul_one, s.value]

/-- At the maximal number of classes, every label different from
its inverse is also the ratio of two nonidentity labels. -/
theorem internal_relation (hp : SplitPair 6 A B)
    (hc : (((labels A ∪ labels B).image orientedLabel).erase 1).card = 5)
    {z : ℂ} (hz : z ∈ labels A ∪ labels B) (hi : z ≠ z⁻¹) :
    ∃ x ∈ labels A ∪ labels B, ∃ y ∈ labels A ∪ labels B,
      x ≠ 1 ∧ y ≠ 1 ∧ x / y = z := by
  obtain ⟨s⟩ := cycle_slots hp.2.2.1 (dvd_refl 5)
  obtain ⟨r⟩ := cycle_slots hp.2.2.2.1 (dvd_refl 5)
  obtain ⟨hs, hr⟩ := only_marks (exact_slots hp hc s r
    (Finset.mem_union_left _ (one_label A)))
  have hz' : z ≠ 1 := fun h => hi (by rw [h, inv_one])
  have h₃ := three_incidences hp (dvd_refl 5) s r hz'
  have hn := exact_slots hp hc s r hz
  have hm : 0 < (incidences s.label z).card + (incidences r.label z).card := by
    rcases Finset.mem_union.mp hz with h | h
    · exact Nat.add_pos_left (marked_positive s h) _
    exact Nat.add_pos_right _ (marked_positive r h)
  by_contra! h
  have ht {C : CyclicTime 29 → ℂ} (t : CycleSlots (completedRow C) 5 6)
      (ht : labels C ⊆ labels A ∪ labels B) (e : Fin 6 × Fin 6)
      (he : e ∈ incidences t.label z) : t.label e.1 = 1 ∨ t.label e.2 = 1 := by
    by_contra! h'
    apply h _ (ht (t.mem_labels e.1)) _ (ht (t.mem_labels e.2)) h'.1 h'.2
    rw [div_eq_mul_inv, Complex.inv_eq_conj (t.unit _)]
    exact (Finset.mem_filter.mp he).2
  have h₁ := marked_count s hs hi (ht s Finset.subset_union_left)
  have h₂ := marked_count r hr hi (ht r Finset.subset_union_right)
  dsimp only at h₃
  omega

end ConductorDescent
