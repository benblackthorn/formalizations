module

public import ConductorDescent.Statements.Families

/-!
# Coverage and the number of extra pairs at the endpoint
-/

public section

namespace ConductorDescent

universe u

/-- Every additional normalized pair belongs to exactly one circle.
Each circle contributes `k - p` such pairs, giving the endpoint count. -/
@[expose]
def EndpointFamilies : Prop :=
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → p = k.minFac → 11 ≤ p → Fintype.card G = 4 * p - 1 → FeitThompson G →
    let extra := normalizedPairs k G \ normalizedPairs p G
    (∀ Q ∈ extra, ∃! C : Set (OrderedRows G), C ∈ circles p G ∧ Q ∈ C) ∧
    (∀ C ∈ circles p G, (C ∩ normalizedPairs k G).encard = ↑k ∧
      (C ∩ extra).encard = ↑(k - p)) ∧
    (normalizedPairs k G).encard =
      (normalizedPairs p G).encard + ↑(k - p) * (circles p G).encard

/-- If each row has consecutive heights, distinct unit parameters give distinct pairs.
For `p ∣ k`, the pair is over `μₖ` exactly when its parameter belongs to `μₖ`. -/
@[expose]
def CircleParameters : Prop :=
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < p → 0 < k → p ∣ k → Fintype.card G = 4 * p - 1 →
    ∀ (P : OrderedRows G) (U : SiteHeights G),
    (P, U) ∈ testedAssignments p G (fun a b => AdjacentHeights a ∧ AdjacentHeights b) →
      Set.InjOn (rephase P U) {z : ℂ | ‖z‖ = 1} ∧
      ∀ z : ℂ, ‖z‖ = 1 → (rephase P U z ∈ normalizedPairs k G ↔ z ∈ roots k)

/-- For consecutive heights in each row the ratio groups agree. If `m` is the order of
the parameter modulo the starting alphabet, both conductors are `p * m`.
Without a finite order, the common group is infinite. -/
@[expose]
def CircleConductors : Prop :=
  ∀ (p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < p → Fintype.card G = 4 * p - 1 →
    ∀ (P : OrderedRows G) (U : SiteHeights G),
    (P, U) ∈ testedAssignments p G (fun a b => AdjacentHeights a ∧ AdjacentHeights b) →
    ∀ z : ℂ, ‖z‖ = 1 →
      let Q := rephase P U z
      ratioGroup Q.1 = ratioGroup Q.2 ∧
      (∀ m : ℕ, IsLeast {j : ℕ | 0 < j ∧ z ^ j ∈ roots p} m →
        Finite (ratioGroup Q.1) ∧ rowConductor Q.1 = p * m ∧ rowConductor Q.2 = p * m) ∧
      ((∀ j : ℕ, 0 < j → z ^ j ∉ roots p) → Infinite (ratioGroup Q.1))

/-- A circle has `p` starting pairs and two simultaneous signs at each.
Counting successful assignments to sites therefore counts each circle `2p` times. -/
@[expose]
def CountCircles : Prop :=
  ∀ (p : ℕ) (G : Type u) [Group G] [Fintype G],
    p.Prime → 11 ≤ p → Fintype.card G = 4 * p - 1 →
    (successfulAssignments p G).Finite ∧ (circles p G).Finite ∧
    (∀ C ∈ circles p G, (C ∩ normalizedPairs p G).encard = ↑p ∧
      ∀ P ∈ C ∩ normalizedPairs p G, ∃ U : SiteHeights G, U ≠ -U ∧
        {V : SiteHeights G | (P, V) ∈ successfulAssignments p G ∧ circle P V = C} = {U, -U}) ∧
    (successfulAssignments p G).encard = ↑(2 * p) * (circles p G).encard

end ConductorDescent
