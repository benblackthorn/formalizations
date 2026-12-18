module

public import ConductorDescent.Applications.CensusCatalogue
public import ConductorDescent.Applications.CensusPaths
import ConductorDescent.Applications.CensusClass

/-!
# Counts of the exhibited pairs and classes

Each chosen pair determines a path to its seed using normalized
pairs at the same alphabet. Distinct seeds remain inequivalent
under the stated relation at every positive power of five.
-/

public section

namespace ConductorDescent.Census

variable {ζ : ℂ} {a : ℕ}

/-- All pairs obtained from the checked variants and translations. -/
@[expose]
noncomputable def exhibited (ζ : ℂ) : Set (CyclicPair 24) :=
  Set.range fun i => evaluate ζ (catalogue i)

/-- The classes of the thirty-four seeds in a fixed ambient alphabet. -/
@[expose]
noncomputable def seedClasses (hζ : IsPrimitiveRoot ζ 5) (ha : 1 ≤ a) :
    Set (Set (CyclicPair 24)) :=
  Set.range fun i => cyclicClass (5 ^ a) (point hζ ha (checked i).1)

theorem exhibited_count (hζ : IsPrimitiveRoot ζ 5) : (exhibited ζ).encard = 405504 := by
  have he : Function.Injective (fun i => evaluate ζ (catalogue i)) :=
    (evaluate_injective hζ).comp catalogue_injective
  rw [exhibited, he.encard_range, ENat.card_eq_coe_fintype_card, index_card]
  rfl

theorem exhibited_subset (hζ : IsPrimitiveRoot ζ 5) (ha : 1 ≤ a) :
    exhibited ζ ⊆ normalizedPairs (5 ^ a) (CyclicTime 24) := by
  rintro _ ⟨i, rfl⟩
  exact (point hζ ha (catalogue_valid i)).property

theorem seedClasses_count (hζ : IsPrimitiveRoot ζ 5) (ha : 1 ≤ a) :
    (seedClasses hζ ha).encard = 34 := by
  have he : Function.Injective (fun i => cyclicClass (5 ^ a) (point hζ ha (checked i).1)) := by
    intro i j hij
    have hi := invariant hζ ha (path_of_equal_classes hij)
    change classKey (readPair ζ (evaluate ζ (seed j))) =
      classKey (readPair ζ (evaluate ζ (seed i))) at hi
    rw [read_evaluate hζ, read_evaluate hζ] at hi
    exact separate_seeds hi.symm
  rw [seedClasses, he.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rfl

theorem seedClasses_subset (hζ : IsPrimitiveRoot ζ 5) (ha : 1 ≤ a) :
    seedClasses hζ ha ⊆ cyclicClasses (5 ^ a) 24 := by
  rintro _ ⟨i, rfl⟩
  exact ⟨_, rfl⟩

theorem classes_of_coverage (hζ : IsPrimitiveRoot ζ 5) (ha : 1 ≤ a)
    (h : normalizedPairs (5 ^ a) (CyclicTime 24) ⊆ exhibited ζ) :
    cyclicClasses (5 ^ a) 24 = seedClasses hζ ha := by
  refine Set.Subset.antisymm ?_ (seedClasses_subset hζ ha)
  rintro _ ⟨P, rfl⟩
  obtain ⟨i, hi⟩ := h P.property
  have hp : point hζ ha (catalogue_valid i) = P := Subtype.ext hi
  rw [← hp]
  exact ⟨i.1.1, classes_eq ((catalogue_reached i).related hζ ha (checked _).1)⟩

end ConductorDescent.Census
