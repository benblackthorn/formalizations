module

public import ConductorDescent.Statements.Families
import ConductorDescent.Interval.CircleCoverage
import ConductorDescent.Interval.EndpointCycles
import ConductorDescent.Interval.MotionCoverage
import ConductorDescent.Interval.ShapeComplete

/-!
# Exhaustion and counting of the endpoint families

Mark the four cycles in each completed row. An extra pair has at least
one nonzero label, so its integral representation returns it to a
successful circle. Disjointness away from the prime alphabet then
gives both uniqueness and the count.
-/

public section

namespace ConductorDescent

universe u

open ConductorDescent.Interval Interval.Labels Interval.Motion

/-- Every additional normalized pair belongs to exactly one circle.
Each circle contributes `k - p` such pairs, giving the endpoint count. -/
theorem endpoint_families :
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → p = k.minFac → 11 ≤ p → Fintype.card G = 4 * p - 1 → FeitThompson G →
    let extra := normalizedPairs k G \ normalizedPairs p G
    (∀ Q ∈ extra, ∃! C : Set (OrderedRows G), C ∈ circles p G ∧ Q ∈ C) ∧
    (∀ C ∈ circles p G, (C ∩ normalizedPairs k G).encard = ↑k ∧
      (C ∩ extra).encard = ↑(k - p)) ∧
    (normalizedPairs k G).encard =
      (normalizedPairs p G).encard + ↑(k - p) * (circles p G).encard := by
  intro k p G _ _ hk least lo n ft extra
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have coverage (Q) (hq : Q ∈ extra) :
      ∃! C : Set (OrderedRows G), C ∈ circles p G ∧ Q ∈ C := by
    obtain ⟨l, r, cyc⟩ := endpoint_cycles hk least lo n hq.1
    obtain ⟨A⟩ := mark (j := 3) hk.ne_zero pp.ne_zero hq.1.1.1 l
    obtain ⟨B⟩ := mark (j := 3) hk.ne_zero pp.ne_zero hq.1.1.2.1 r
    have active : ∃ i, pair A.code B.code i ≠ 0 := by
      by_contra! zero
      exact hq.2 ⟨⟨A.over_prime (fun i => zero (.inl i)), B.over_prime (fun i => zero (.inr i)),
        hq.1.1.2.2⟩, hq.1.2⟩
    have span := Shape.span pp least lo n ft hq.1.1.1 hq.1.1.2.1 cyc active
    exact unique_when_covered hk least lo n hq
      (covered A B pp lo n ft hq.1.1.1 hq.1.1.2.1 cyc active span)
  exact ⟨coverage, points_per_circle hk least lo n,
    (endpoint_count_iff hk least lo n).2.mpr coverage⟩

end ConductorDescent
