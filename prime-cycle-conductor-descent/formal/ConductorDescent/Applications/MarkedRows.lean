module

public import ConductorDescent.Applications.DigitBin
import ConductorDescent.Applications.CycleOccurrences

/-!
# The six labels of a completed row

The digit in the slot containing the correction is zero. A digit
that occurs k times therefore has 5k physical sites, with one
site removed at zero. This describes both the sizes and the set
of labels present before adding the correction.
-/

public section

namespace ConductorDescent

open SharpData

/-- The labels on the six slots in any specified order. -/
@[expose]
def MarkedRow (A : CyclicTime 29 → ℂ) (L : ℕ) (ζ : ℂ) (u : Fin 6 → Fin 25) : Prop :=
  ∃ s : CycleSlots (completedRow A) L 6, ∀ i, s.label i = SharpData.phase ζ (u i)

/-- The number of sites left after removing the correction. -/
@[expose]
def blockCard (u : Fin 6 → Fin 25) (d : Fin 25) : ℕ :=
  5 * (Finset.univ.filter fun i => u i = d).card - if d = 0 then 1 else 0

variable {A : CyclicTime 29 → ℂ} {L : ℕ} {ζ : ℂ} {u : Fin 6 → Fin 25}

theorem MarkedRow.card (h : MarkedRow A L ζ u) (hζ : IsPrimitiveRoot ζ 25) (d : Fin 25) :
    (physicalBlock A L (SharpData.phase ζ d)).card = blockCard u d := by
  obtain ⟨s, hs⟩ := h
  let C := Finset.univ.filter fun i => u i = d
  have he := Finset.sum_card_fiberwise_eq_card_filter Finset.univ C s.slot
  simp only [s.five, Finset.sum_const, smul_eq_mul] at he
  have hh : occurrences (fun x => completedRow A x ^ L) (SharpData.phase ζ d) = 5 * C.card := by
    rw [Nat.mul_comm, he]
    simp only [occurrences, s.value, hs, (phase_injective hζ).eq_iff, C,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hd : 1 = SharpData.phase ζ d ↔ d = 0 := by
    rw [← phase_zero ζ, (phase_injective hζ).eq_iff, eq_comm]
  rw [occurrences_sum, Fintype.sum_option, ← Multiplicative.ofAdd.sum_comp] at hh
  rw [physicalBlock, labelBlock, Finset.card_filter, blockCard]
  change _ = 5 * C.card - _
  rw [← hh]
  simp only [completedRow, Option.elim_none, Option.elim_some, one_pow, hd,
    Function.comp_apply, Nat.add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp [*]

theorem MarkedRow.labels (h : MarkedRow A L ζ u) (hζ : IsPrimitiveRoot ζ 25) :
    rowLabels L A = (Finset.univ.image u).image (SharpData.phase ζ) := by
  ext z
  constructor
  · obtain ⟨s, hs⟩ := h
    intro hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    change completedRow A (some x) ^ L ∈ _
    rw [s.value, hs]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  intro hz
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hd
  have hn : 0 < (Finset.univ.filter fun i => u i = d).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hm : 0 < (physicalBlock A L (SharpData.phase ζ d)).card := by
    rw [h.card hζ, blockCard]
    split <;> omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hm
  exact Finset.mem_image.mpr
    ⟨Multiplicative.ofAdd x, Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩

end ConductorDescent
