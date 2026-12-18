module

import ConductorDescent.Interval.CircleIntersection
public import ConductorDescent.Interval.Counting
import ConductorDescent.Interval.CountPairs
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting the points reached by the circles

The circles are disjoint outside the starting alphabet. Their extra
points and all prime-alphabet points give a lower bound for the
normalized count. Equality is equivalent to covering the extra points.
Neither direction needs a solvability assumption.
-/

public section

namespace ConductorDescent.Interval

universe u

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G]

/-- Points covered outside the prime alphabet are uniquely covered. -/
theorem unique_when_covered (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1)
    {Q : OrderedRows G} (hq : Q ∈ normalizedPairs k G \ normalizedPairs p G)
    (hit : ∃ C ∈ circles p G, Q ∈ C) :
    ∃! C : Set (OrderedRows G), C ∈ circles p G ∧ Q ∈ C := by
  obtain ⟨C, hc, q⟩ := hit
  exact ⟨C, ⟨hc, q⟩, fun _ h => circles_meeting hk least lo n h.1 hc hq h.2 q⟩

/-- The contribution from the distinct circles is exact on their union. -/
theorem count_on_union (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) :
    let extra := normalizedPairs k G \ normalizedPairs p G
    (⋃ C ∈ circles p G, C ∩ extra).encard = ↑(k - p) * (circles p G).encard := by
  intro extra
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have fin := (count_circles p G pp lo n).2.1
  let f := fun C => C ∩ extra
  have dis : (circles p G).PairwiseDisjoint f := by
    intro C hc D hd ne
    exact Set.disjoint_left.mpr fun _ l r =>
      ne (circles_meeting hk least lo n hc hd l.2 l.1 r.1)
  rw [fin.encard_biUnion dis, finsum_mem_eq_finite_toFinset_sum _ fin]
  calc
    _ = ∑ _C ∈ fin.toFinset, (↑(k - p) : ℕ∞) :=
      Finset.sum_congr rfl fun C h => (points_per_circle hk least lo n C (fin.mem_toFinset.mp h)).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, fin.encard_eq_coe_toFinset_card, mul_comm]

/-- For every group the claimed count is a lower bound, sharp precisely
when every additional pair occurs on a circle. -/
theorem endpoint_count_iff (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) :
    let extra := normalizedPairs k G \ normalizedPairs p G
    let expected := (normalizedPairs p G).encard + ↑(k - p) * (circles p G).encard
    expected ≤ (normalizedPairs k G).encard ∧
      ((normalizedPairs k G).encard = expected ↔
        ∀ Q ∈ extra, ∃! C : Set (OrderedRows G), C ∈ circles p G ∧ Q ∈ C) := by
  intro extra expected
  let U := ⋃ C ∈ circles p G, C ∩ extra
  let T := normalizedPairs p G ∪ U
  have member (Q) : Q ∈ U ↔ ∃ C ∈ circles p G, Q ∈ C ∧ Q ∈ extra := by
    simp only [U, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  have sub : U ⊆ extra := by
    intro Q h
    obtain ⟨_, _, _, q⟩ := (member Q).mp h
    exact q
  have incl : T ⊆ normalizedPairs k G := Set.union_subset
    (normalized_mono (least ▸ Nat.minFac_dvd k)) (fun _ h => (sub h).1)
  have dis : Disjoint (normalizedPairs p G) U :=
    Set.disjoint_left.mpr fun _ h e => (sub e).2 h
  have size : T.encard = expected := by
    rw [Set.encard_union_eq dis]
    exact congrArg (_ + ·) (count_on_union hk least lo n)
  refine ⟨size ▸ Set.encard_le_encard incl, ?_⟩
  constructor
  · intro h Q hq
    have fin := (normalized_finite (G := G) (by omega : 0 < k)).subset incl
    have all := fin.eq_of_subset_of_encard_le incl (by rw [size, h])
    have hit : Q ∈ T := all ▸ hq.1
    obtain ⟨C, hc, q, _⟩ := (member Q).mp (hit.resolve_left hq.2)
    exact unique_when_covered hk least lo n hq ⟨C, hc, q⟩
  · intro cover
    have reverse : normalizedPairs k G ⊆ T := by
      intro Q hq
      by_cases small : Q ∈ normalizedPairs p G
      · exact .inl small
      obtain ⟨C, ⟨hc, q⟩, _⟩ := cover Q ⟨hq, small⟩
      exact .inr ((member Q).mpr ⟨C, hc, q, hq, small⟩)
    exact (congrArg Set.encard (Set.Subset.antisymm reverse incl)).trans size

end ConductorDescent.Interval
