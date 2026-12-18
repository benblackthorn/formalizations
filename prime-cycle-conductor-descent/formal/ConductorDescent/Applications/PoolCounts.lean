module

public import ConductorDescent.Applications.JointRows
public import ConductorDescent.Applications.LetterPositions

/-!
# Counting labels in the two completed rows

Work on the disjoint union of the completed sites, which includes
two separate correction positions.
-/

public section

namespace ConductorDescent

variable {n r : ℕ} [NeZero n] {A B : CyclicTime n → ℂ}

/-- The physical rows, each augmented by its own extra one. -/
@[expose]
def augmented (A B : CyclicTime n → ℂ) : Option (CyclicTime n) ⊕ Option (CyclicTime n) → ℂ :=
  jointRow (completedRow A) (completedRow B)

/-- The label set of the two rows is recovered from the augmented list. -/
theorem labels_augmented (A B : CyclicTime n → ℂ) :
    labels A ∪ labels B = Finset.univ.image fun i => augmented A B i ^ 5 := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with ha | hb
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨.inl i, Finset.mem_univ _, rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨.inr j, Finset.mem_univ _, rfl⟩
  · intro hz
    obtain ⟨i | j, _, rfl⟩ := Finset.mem_image.mp hz
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

/-- Every occurrence of a letter brings five occurrences of its label. -/
theorem SplitPair.augmented_multiplicity (hp : SplitPair r A B) (z : ℂ) :
    occurrences (fun i => augmented A B i ^ 5) (z ^ 5) =
      5 * occurrences (augmented A B) z := by
  have h (W : Option (CyclicTime n) → ℂ) (hs : SplitsIntoCycles r 5 W) :=
    label_multiplicity hs z
  rw [occurrences_sum, occurrences_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Nat.mul_add]
  have ha := h _ hp.2.2.1
  have hb := h _ hp.2.2.2.1
  simp only [occurrences_sum] at ha hb
  exact congrArg₂ (· + ·) ha hb

/-- Away from one the augmented and physical multiplicities coincide. -/
theorem augmented_count (A B : CyclicTime n → ℂ) {z : ℂ} (hz : z ≠ 1) :
    occurrences (augmented A B) z = pairCount A B z := by
  rw [pairCount, ← completed_occurrences A hz, ← completed_occurrences B hz,
    occurrences_sum, Fintype.sum_sum_type, occurrences_sum, occurrences_sum]
  rfl

/-- There are at least two copies of one on the augmented list. -/
theorem augmented_ones (A B : CyclicTime n → ℂ) : 2 ≤ occurrences (augmented A B) 1 := by
  rw [occurrences_sum, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  change 2 ≤ ((if (1 : ℂ) = 1 then 1 else 0) + (∑ i, if A i = 1 then 1 else 0)) +
    ((if (1 : ℂ) = 1 then 1 else 0) + (∑ i, if B i = 1 then 1 else 0))
  simp only [ite_true]
  omega

end ConductorDescent
