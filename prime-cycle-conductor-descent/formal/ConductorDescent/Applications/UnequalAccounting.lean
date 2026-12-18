module

public import ConductorDescent.Applications.UnequalTrials

/-!
# Adding counts of admissible differences

A successful block has a count strictly below the failure
value. Adjacent blocks cover the union of their intervals.
-/

public section

namespace ConductorDescent.Unequal

/-- Consecutive intervals with their aggregate upper bound. -/
inductive Budget : ℕ → ℕ → ℕ → Prop where
  | piece {a w d n : ℕ} (hc : count a w d = n) (hn : n ≤ 124000) : Budget a w n
  | append {a w n r m : ℕ} (h : Budget a w n) (g : Budget (a + w) r m) :
      Budget a (w + r) (n + m)

end ConductorDescent.Unequal
