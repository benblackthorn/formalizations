module

public import ConductorDescent.Interval.AlphabetAndLags
public import ConductorDescent.Interval.Circles
public import ConductorDescent.Interval.DescentAndCounts

/-!
# Descent through four cycles, the phase count and the endpoint families

At the endpoint each extra pair lies on exactly one circle.
The number of circles can be zero. It is still unknown whether
a circle exists for any prime of at least eleven.
-/

public section

namespace ConductorDescent

-- A zero sum can fail to survive projection.
example : ∃ k r m : ℕ, r.Prime ∧ r ∣ k ∧ ∃ W : (Fin m → ℂ),
    IsRow k W ∧ rowSum W = 0 ∧ rowSum W ≠ rowSum (primaryProjection k r ∘ W) := by
  obtain ⟨k, r, m, _, hr, hd, _, W, hw, hz, hp⟩ := projection_can_change_sums
  exact ⟨k, r, m, hr, hd, W, hw, hz, fun h => hp (h.symm.trans hz)⟩

-- Negating the heights on just one row can destroy the lag equalities.
example : ∃ P ∈ normalizedPairs 2 (CyclicTime 7), ∃ U : SiteHeights (CyclicTime 7),
    (P, U) ∈ successfulAssignments 2 (CyclicTime 7) ∧
    (P, (U.1, -U.2)) ∉ successfulAssignments 2 (CyclicTime 7) := by
  obtain ⟨_, _, _, good, _, _, _, _, _, bad⟩ := binary_circle
  exact ⟨_, binary_examples.1, _, good, bad⟩

end ConductorDescent
