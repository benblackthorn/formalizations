module

public import ConductorDescent.Applications.ParityEnergy

/-!
# Summing over colors in one label

All quantities are computed on the physical sites. A fiber contains
the distinct letters, so its cardinality need not equal its number
of sites.
-/

public section

namespace ConductorDescent

/-- The colors present over a given label. -/
@[expose]
noncomputable def colorSet (W : CyclicTime 24 → ℂ) (u : ℂ) : Finset ℂ :=
  (Finset.univ.image W).filter fun z => z ^ 5 = u

/-- Sum of squared imbalances at one label. -/
@[expose]
noncomputable def colorEnergy (W : CyclicTime 24 → ℂ) (u : ℂ) : ℤ :=
  ∑ z ∈ colorSet W u, imbalance W z ^ 2

variable {W : CyclicTime 24 → ℂ} {u z : ℂ}

theorem color_pos (hz : z ∈ colorSet W u) : 0 < occurrences W z := by
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩

theorem colors_nonempty (hu : u ∈ Finset.univ.image (fifthWord W)) :
    (colorSet W u).Nonempty := by
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hu
  exact ⟨W i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi, he⟩⟩

private theorem label_filter (W : CyclicTime 24 → ℂ) (u : ℂ) (i : CyclicTime 24) :
    W i ∈ colorSet W u ↔ fifthWord W i = u := by
  rw [colorSet, Finset.mem_filter, and_iff_right (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  rfl

theorem color_sum (W : CyclicTime 24 → ℂ) (u : ℂ) :
    ∑ z ∈ colorSet W u, imbalance W z = imbalance (fifthWord W) u := by
  unfold imbalance
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_ite_eq, label_filter]

theorem color_count (W : CyclicTime 24 → ℂ) (u : ℂ) :
    ∑ z ∈ colorSet W u, occurrences W z = occurrences (fifthWord W) u := by
  simp only [occurrences]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [label_filter]

theorem energy_sum (W : CyclicTime 24 → ℂ) :
    ∑ u ∈ Finset.univ.image (fifthWord W), colorEnergy W u = signEnergy W := by
  refine Finset.sum_fiberwise_of_maps_to (g := fun z : ℂ => z ^ 5) ?_ _
  intro z hz
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨i, hi, congrArg (fun x : ℂ => x ^ 5) he⟩

end ConductorDescent
