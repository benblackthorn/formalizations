module

public import ConductorDescent.Applications.LinkedFourteen
import ConductorDescent.Applications.MaskExamples

/-!
# Applying the exclusion to unequal masks at two

The two masks at two in this example have ten and five sites.
Only the masks at one must agree under the translated reflection.
-/

public section

namespace ConductorDescent

/-- A linked pair of residue words with different sizes at two and no joint lift. -/
theorem example_linked_exclusion : ∃ u v : ResidueWord,
    occupiedResidues u = {0, 1, 2, 3} ∧ occupiedResidues v = {0, 1, 2, 3} ∧
    (residueMask u 0).card = 4 ∧ (residueMask v 0).card = 14 ∧
    (residueMask u 1).card = 5 ∧ (residueMask v 1).card = 5 ∧
    (∃ t : CyclicTime 29, (residueMask u 1).image (fun j => t * j⁻¹) = residueMask v 1) ∧
    (residueMask u 2).card = 10 ∧ (residueMask v 2).card = 5 ∧
    ¬ ∃ (ξ : ℂ) (A B : CyclicTime 29 → ℂ), IsPrimitiveRoot ξ 25 ∧
      (A, B) ∈ normalizedPairs 25 (CyclicTime 29) ∧
      IsResidueWord ξ A u ∧ IsResidueWord ξ B v := by
  obtain ⟨u, v, hu, hv, hd, hw, ha, hb, ht, hx, hz⟩ := example_linked_masks
  exact ⟨u, v, hu, hv, hd, hw, ha, hb, ht, hx, hz,
    linked_four_fourteen u v hu hv hd hw ha hb ht⟩

end ConductorDescent
