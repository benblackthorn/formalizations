module

public import ConductorDescent.Applications.SlotMasks
import ConductorDescent.Applications.SlotContributions
import ConductorDescent.Applications.SlotDivisibility

/-!
# At least three incidences

Count by ordered pairs of pentagons, even when they carry equal
labels. Combining physical divisibility with the difference table
bound excludes both one and two incidences.
-/

public section

namespace ConductorDescent

variable {L : ℕ} {A B : CyclicTime 29 → ℂ}

/-- Whenever a nonidentity ratio occurs it is realized by at least
three ordered pairs of slots across the two rows. -/
theorem three_incidences (hp : SplitPair 6 A B) (hl : 5 ∣ L)
    (s : CycleSlots (completedRow A) L 6) (r : CycleSlots (completedRow B) L 6)
    {z : ℂ} (hz : z ≠ 1) :
    let c := (incidences s.label z).card + (incidences r.label z).card
    c = 0 ∨ 3 ≤ c := by
  let C := (incidences s.label z).disjSum (incidences r.label z)
  let f := Sum.elim
    (fun e : Fin 6 × Fin 6 => differenceCount (slotMask s e.1) (slotMask s e.2))
    (fun e : Fin 6 × Fin 6 => differenceCount (slotMask r e.1) (slotMask r e.2))
  have ht : ∀ i ∈ C, SlotTable (f i) := by
    rintro (i | i) hi
    · exact incidence_table s hz (Finset.inl_mem_disjSum.mp hi)
    exact incidence_table r hz (Finset.inr_mem_disjSum.mp hi)
  have hd (d : ZMod 29) : 5 ∣ ∑ i ∈ C, f i d := by
    obtain ⟨t, rfl⟩ := neg_surjective d
    simp only [C, f, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr,
      slot_contribution s, slot_contribution r]
    exact physical_bins hp hl _ hz
  simpa only [C, Finset.card_disjSum] using three_tables ht hd

end ConductorDescent
