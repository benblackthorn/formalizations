module

public import ConductorDescent.NineMotion.Middle.Filter
public import ConductorDescent.NineMotion.Middle.Targets4
public import ConductorDescent.NineMotion.Middle.Targets5

/-!
# The list for one normalized mask
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

/-- Use the size-four targets for the first 33 masks and the size-five targets thereafter. -/
@[expose] def choices (i : ℕ) := if i < 33 then targets4 else targets5

theorem Match.mem_choices {i r : ℕ} {d : Site} {T U V : Mask} (h : Match i r d T U V) :
    target r d.val U.card ∈ choices i := by
  have hg := h.required_mem h.entry_lt
  unfold count at hg
  rw [choices,← verified4,← verified5]
  split <;> simp_all only [↓reduceIte]

end ConductorDescent.NineMotion.Middle.Pairs
