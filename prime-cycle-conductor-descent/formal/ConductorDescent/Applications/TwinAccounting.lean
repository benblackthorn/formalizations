module

public import ConductorDescent.Applications.TwinStart

/-!
# Combining consecutive bounds on the weighted masks

For each contiguous block verify the actual dimension,
both group endpoints and the upper count. The failure
value sits strictly above the combined target.
-/

public section

namespace ConductorDescent.Twin

/-- A partition into checked windows with their aggregate upper count. -/
inductive Budget : ℕ → ℕ → ℕ → Prop where
  | piece {a w d n : ℕ} (hc : ceiling a w d = n)
      (hg : group a = d ∧ group (a + w - 1) = d ∧ n ≤ 59803) : Budget a w n
  | append {a w n r m : ℕ} (h : Budget a w n) (g : Budget (a + w) r m) :
      Budget a (w + r) (n + m)

end ConductorDescent.Twin
