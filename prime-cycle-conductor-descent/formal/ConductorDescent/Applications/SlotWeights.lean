module

public import ConductorDescent.Applications.SlotMasks
public import ConductorDescent.Applications.LabelBound

/-!
# Slot counts at equality in the phase bound

If all five nonidentity classes occur, each class contributes exactly
two slots to the two completed rows, including the identity class.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ}

/-- Every numbered slot contributes its label to the set. -/
theorem CycleSlots.mem_labels (s : CycleSlots (completedRow A) 5 6) (i : Fin 6) :
    s.label i ∈ labels A := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp ((s.five i).symm ▸ (by decide : 0 < 5) :
    0 < (Finset.univ.filter fun x => s.slot x = i).card)
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by rw [s.value, (Finset.mem_filter.mp hx).2]⟩

theorem CycleSlots.marked (s : CycleSlots (completedRow A) 5 6) :
    s.label (s.slot none) = 1 := by
  rw [← s.value]
  exact one_pow _

private theorem oriented_weight (s : CycleSlots (completedRow A) 5 6) (z : ℂ) :
    occurrences (fun i => orientedLabel (completedRow A i ^ 5)) z =
      occurrences (orientedLabel ∘ s.label) z * 5 := by
  let C := Finset.univ.filter fun i => orientedLabel (s.label i) = z
  have he := Finset.sum_card_fiberwise_eq_card_filter Finset.univ C s.slot
  simp only [s.five, Finset.sum_const, smul_eq_mul] at he
  change _ = C.card * 5
  rw [he]
  simp only [occurrences, C, s.value, Finset.mem_filter, Finset.mem_univ, true_and]

/-- At maximal class count every occupied class has two slots. -/
theorem exact_slots (hp : SplitPair 6 A B)
    (hc : (((labels A ∪ labels B).image orientedLabel).erase 1).card = 5)
    (s : CycleSlots (completedRow A) 5 6) (r : CycleSlots (completedRow B) 5 6)
    {z : ℂ} (hz : z ∈ labels A ∪ labels B) :
    occurrences (orientedLabel ∘ s.label) (orientedLabel z) +
      occurrences (orientedLabel ∘ r.label) (orientedLabel z) = 2 := by
  have he := (hp.label_estimate (by decide)).2 hc (by decide) _
    (Finset.mem_image_of_mem _ hz)
  have hm : occurrences (fun i => orientedLabel (augmented A B i ^ 5)) (orientedLabel z) =
      occurrences (fun i => orientedLabel (completedRow A i ^ 5)) (orientedLabel z) +
        occurrences (fun i => orientedLabel (completedRow B i ^ 5)) (orientedLabel z) := by
    rw [occurrences_sum, Fintype.sum_sum_type, occurrences_sum, occurrences_sum]
    rfl
  rw [hm, oriented_weight s, oriented_weight r] at he
  omega

end ConductorDescent
