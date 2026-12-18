module

public import ConductorDescent.Applications.DigitAddresses

/-!
# Membership of the numbered mask pairs

Every pair in the roster has an address among the first 327.
The size of the roster gives the converse without using any
digit-system calculation.
-/

public section

namespace ConductorDescent.DigitCheck

open OddCatalog

theorem address_mem {n : ℕ} (hn : n < 327) : address n ∈ roster := by
  have hsub : roster ⊆ (Finset.range 327).image address := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := reaches hr
    exact Finset.mem_image_of_mem address (Finset.mem_range.mpr hj)
  have hcover : roster = (Finset.range 327).image address := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [exact_size]
    exact Finset.card_image_le.trans (by rw [Finset.card_range])
  rw [hcover]
  exact Finset.mem_image_of_mem address (Finset.mem_range.mpr hn)

end ConductorDescent.DigitCheck
