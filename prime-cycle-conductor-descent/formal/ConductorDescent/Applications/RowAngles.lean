module

public import ConductorDescent.Applications.ShortAngles

/-!
# Angles that respect only within-row differences

In a corrected lag the two endpoints of each product always come
from a single row. Equalities involving a cross-row quotient are
irrelevant. This observation reduces the finite obstruction to a
lift on two small sets separately, comparing their differences.
-/

public section

namespace ConductorDescent

/-- An ordered pair of elements coming from one of two sets. -/
@[expose]
def Within {α : Type*} (S T : Finset α) (x y : α) : Prop :=
  (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T)

theorem Within.mem {α : Type*} [DecidableEq α] {S T : Finset α} {x y : α}
    (h : Within S T x y) : x ∈ S ∪ T ∧ y ∈ S ∪ T := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
  exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hy⟩

/-- Real representatives which respect all ratios encountered
in the corrected lag lists. -/
structure RowAngles (S T : Finset ℂ) (d : ℕ) (h : ℂ → ℝ) : Prop where
  fixed : h 1 = 0
  recover : ∀ z ∈ S ∪ T, ‖z‖ = 1 → turn (h z) = z ^ d
  differences : ∀ {x y z w : ℂ}, Within S T x y → Within S T z w →
    ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → ‖w‖ = 1 →
    x / y = z / w → h x - h y = h z - h w

theorem CompatibleAngles.rows {S T : Finset ℂ} {d : ℕ} {h : ℂ → ℝ}
    (ha : CompatibleAngles (S ∪ T) d h) : RowAngles S T d h :=
  ⟨ha.fixed, ha.recover, fun h₁ h₂ =>
    ha.differences h₁.mem.1 h₁.mem.2 h₂.mem.1 h₂.mem.2⟩

end ConductorDescent
