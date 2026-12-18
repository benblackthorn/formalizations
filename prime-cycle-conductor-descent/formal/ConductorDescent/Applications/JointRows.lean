module

public import ConductorDescent.Applications.MovingPairs

/-!
# Combining the two physical rows

The disjoint union of their index sets allows both rows to be treated
at once. In particular we can count all sites outside the fifth roots.
-/

public section

namespace ConductorDescent

variable {G : Type*} {A B : G → ℂ} {k : ℕ}

/-- The two rows on the disjoint union of their physical sites. -/
@[expose]
def jointRow (A B : G → ℂ) : G ⊕ G → ℂ := Sum.elim A B

/-- Membership in an alphabet can be tested on the disjoint union. -/
theorem joint_alphabet : IsRow k (jointRow A B) ↔ IsRow k A ∧ IsRow k B := by
  constructor
  · intro h
    exact ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  · rintro ⟨ha, hb⟩ (i | j)
    · exact ha i
    · exact hb j

/-- Taking the disjoint union commutes with the tilt. -/
theorem joint_tilt (h : ℂ → ℝ) (t : ℝ) (A B : G → ℂ) :
    jointRow (tiltRow 5 h t A) (tiltRow 5 h t B) = tiltRow 5 h t (jointRow A B) := by
  funext x
  cases x <;> rfl

/-- Every physical letter of a split pair has norm one. -/
theorem SplitPair.joint_norm [Group G] {r : ℕ} (hp : SplitPair r A B) (x : G ⊕ G) :
    ‖jointRow A B x‖ = 1 := by
  cases x with
  | inl i => exact hp.1 i
  | inr i => exact hp.2.1 i

/-- The label of each physical letter is among the labels used in the tilt. -/
theorem joint_label [Fintype G] (A B : G → ℂ) (x : G ⊕ G) :
    jointRow A B x ^ 5 ∈ labels A ∪ labels B := by
  cases x with
  | inl i => exact Finset.mem_union_left _ (label_mem A i)
  | inr i => exact Finset.mem_union_right _ (label_mem B i)

end ConductorDescent
